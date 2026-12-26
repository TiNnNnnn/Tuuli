//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLProjMatcher.h
//
//	@doc:
//		Stage ① symbol binding for the Proj operator (see
//		docs/WETUNE_ORCA_PER_OP_THREESTAGE.md and docs/DSL_WETUNE_ALIGNMENT.md M1).
//
//		DSL   : Proj<a s [e]>(base) — dependencies, ordered outputs, optional list.
//		ORCA  : CLogicalProject(base, CScalarProjectList(prEl0, prEl1, ...))  where
//		        each CScalarProjectElement::Pcr() defines one projected CColRef.
//
//		This matcher validates the Project shape, binds referenced columns to
//		<a> and ordered defined columns to <s>, and captures the list when <e>
//		is present. Dependencies and outputs differ for computed expressions.
//		The relational child recurses through the generic matcher. Legacy views
//		remain separate from the exact typed-list and DISTINCT paths.
//
//		This is deliberately NOT folded into the generic FMatchChildren recursion:
//		like Filter, Proj carries scalar structure (the project list) that only
//		operator-specific code knows how to read, so CDSLMatcher intercepts
//		EdslopProj and routes here.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLProjMatcher_H
#define GPOPT_CDSLProjMatcher_H

#include "gpos/base.h"

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

// fwd decl — the generic matcher the relational child recurses back into
class CDSLMatcher;

//---------------------------------------------------------------------------
//	@class:
//		CDSLProjMatcher
//
//	@doc:
//		Matches either the WeTune-compatible Proj<a s> view or MONSOON's exact
//		Compute<e a s> view against an ORCA CLogicalProject.
//		Constructed per match attempt with the transient pool and a back-reference
//		to the generic matcher (so the relational child can recurse). Owns no state
//		beyond those.
//---------------------------------------------------------------------------
class CDSLProjMatcher
{
private:
	CMemoryPool *m_mp;

	// generic matcher to recurse the relational child into (not owned)
	const CDSLMatcher *m_pmatcher;

	BOOL FBindProjectColumns(CExpression *list, const CDSLSymbol *attrs,
		const CDSLSymbol *schema, CDSLModel *model) const;
	BOOL FMatchLegacyProjection(const CDSLOp *pop, CExpression *project, CDSLModel *model) const;
	BOOL FMatchProjectList(const CDSLOp *pop, CExpression *project,
		CExpression *input, CDSLModel *model) const;
	BOOL FMatchDistinctProgram(const CDSLOp *pop, CExpression *group, CDSLModel *model) const;

public:
	CDSLProjMatcher(const CDSLProjMatcher &) = delete;

	CDSLProjMatcher(CMemoryPool *mp, const CDSLMatcher *pmatcher)
		: m_mp(mp), m_pmatcher(pmatcher)
	{
		GPOS_ASSERT(nullptr != mp);
		GPOS_ASSERT(nullptr != pmatcher);
	}

	// Match a Proj-rooted DSL template against a live CLogicalProject, or against
	// the memo-safe Select(TRUE, pure-dedup) identity view produced by an earlier
	// DSL dedup drop. Returns true iff symbols and the relational child match.
	BOOL FMatch(const CDSLOp *popProj, CExpression *pexprProject,
				CDSLModel *pmodel) const;

	// Match the RHS against the selected columns carried by IN, ANY or ALL.
	BOOL FMatchMembershipInput(const CDSLOp *membership, CExpression *input,
							   CColRefArray *selected, CDSLModel *model) const;

	// Native expression bindings: a pure global grouping is DISTINCT over the
	// ordered grouping columns, optionally computed by its immediate Project.
	static BOOL FDistinctCarrier(COperator::EOperatorId op);
	BOOL FMatchDistinct(const CDSLOp *popProj, CExpression *pexprAgg,
						CDSLModel *pmodel) const;

	// Compute<e a s> is an exact ComputeScalar/LET view: e owns the complete
	// CScalarProjectList, a its referenced columns and s its defined columns.
	// Unlike Proj, it has no virtual shells, pruning semantics, or child peeling.
	BOOL FMatchCompute(const CDSLOp *popCompute, CExpression *pexprProject,
					 CDSLModel *pmodel) const;
};
}  // namespace gpopt

#endif	// !GPOPT_CDSLProjMatcher_H
