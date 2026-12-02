// WeTune subset matching and residual preservation on a normalized Select.
#ifndef GPOPT_CDSLLegacyFilterMatcher_H
#define GPOPT_CDSLLegacyFilterMatcher_H

#include "gpos/base.h"

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

// fwd decl — the generic matcher the base op recurses back into
class CDSLMatcher;

//---------------------------------------------------------------------------
//	@class:
//		CDSLLegacyFilterMatcher
//
//	@doc:
//		Matches a DSL Filter chain against an ORCA CLogicalSelect. For an inner
//		join whose single-side Filter was already pushed into an input, it consumes
//		the equivalent pre-pushdown Select(Join) view from CDSLMatchView. Constructed per
//		match attempt with the transient pool and a back-reference to the generic
//		matcher (so the chain base can recurse). Owns no state beyond those.
//---------------------------------------------------------------------------
class CDSLLegacyFilterMatcher
{
private:
	CMemoryPool *m_mp;

	// generic matcher to recurse the chain's base op into (not owned)
	const CDSLMatcher *m_pmatcher;

	// complete rule (not owned), used only to constrain ambiguous conjunct
	// assignments by source-side AttrsEq/PredicateEq declarations.
	const CDSLRule *m_prule;

	// try to assign DSL Filters[ulFilter..] to conjuncts, backtracking without
	// mutating the model. Distinct conjuncts are preferred, but a conjunct may be
	// reused as the normalized view of Filter(p, Filter(p, child)). rgfUsed marks
	// conjuncts consumed at least once and rgulAssigned stores each selection.
	BOOL FAssign(const CDSLOp **rgpopFilters, ULONG ulFilters, ULONG ulFilter,
				 CExpressionArray *pdrgpexprConj, const CDSLOp *popBase,
				 CExpression *pexprBase, BOOL *rgfUsed,
				 ULONG *rgulAssigned) const;

	// Check source-side equality constraints between a proposed Filter binding
	// and filters already assigned on this branch.
	BOOL FAssignmentCompatible(const CDSLOp **rgpopFilters, ULONG ulFilter,
						   CExpressionArray *pdrgpexprConj,
						   const ULONG *rgulAssigned, const CDSLOp *popBase,
						   CExpression *pexprBase,
						   CExpression *pexprCandidate) const;

	// If a source AttrsEq connects this Filter's attrs to a direct Join key,
	// reject conjunct candidates that use different columns before committing
	// bindings. This extends constraint-aware backtracking across the Filter/base
	// boundary without adding rollback state to CDSLModel.
	BOOL FBaseAssignmentCompatible(const CDSLOp *popFilter,
								   const CDSLOp *popBase,
								   CExpression *pexprBase,
								   CExpression *pexprCandidate) const;

	// Bind Filter<p,local[,outer]>. The legacy vector receives every dependency;
	// the extended vectors partition dependencies by the actual child output.
	BOOL FBindFilterSymbols(const CDSLOp *popFilter, CExpression *pexprConj,
							CExpression *pexprBase,
							CDSLModel *pmodel) const;

	// after a successful assignment, record the conjuncts left unused on the
	// model as residual (AddRef'd), for the instantiator to preserve.
	void RecordResidual(CExpressionArray *pdrgpexprConj, const BOOL *rgfUsed,
						CDSLModel *pmodel) const;

public:
	CDSLLegacyFilterMatcher(const CDSLLegacyFilterMatcher &) = delete;

	CDSLLegacyFilterMatcher(CMemoryPool *mp, const CDSLMatcher *pmatcher,
					  const CDSLRule *prule)
		: m_mp(mp), m_pmatcher(pmatcher), m_prule(prule)
	{
		GPOS_ASSERT(nullptr != mp);
		GPOS_ASSERT(nullptr != pmatcher);
	}

	BOOL FMatchSelectChain(const CDSLOp *root, CExpression *select, CDSLModel *model) const;
};
}  // namespace gpopt

#endif	// !GPOPT_CDSLLegacyFilterMatcher_H
