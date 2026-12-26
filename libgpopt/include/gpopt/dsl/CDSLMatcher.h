//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLMatcher.h
//
//	@doc:
//		Stage ① of the three-stage rewrite (WeTune Match.java): match a rule's
//		source template (a CDSLOp tree) against a live logical CExpression,
//		binding the template's placeholder symbols into a CDSLModel.
//
//		This class owns ONLY the GENERIC skeleton, mirroring WeTune's
//		Match.matchOne dispatch:
//		  * Input<t> — an OPAQUE relational placeholder: matches any logical
//		    subtree and binds the table symbol without fixing its operator kind.
//		    Scalar/physical expressions are rejected. This is the recursion's leaf.
//		  * every other operator — an IDENTITY gate: the DSL op's mapped ORCA
//		    EOperatorId must equal pexpr->Pop()->Eopid(); then its own symbols are
//		    bound and its RELATIONAL children are matched positionally.
//
//		ORCA-to-DSL representation differences are decoded centrally by
//		CDSLMatchView. Per-operator SYMBOL binding and semantic validation remain
//		delegated to dedicated collaborators (see
//		docs/WETUNE_ORCA_PER_OP_THREESTAGE.md):
//		  * Filter <p a>              -> versioned Filter matcher
//		  * InnerJoin/LeftJoin <a a>  -> join-key extraction (#27)
//		  * Proj <a s> / Agg <a a f s p> -> attrs/schema binding (#27)
//		These collaborators bind symbols before recursing. The generic fallback
//		only checks operator identity and relational children.
//
//		Column/subtree AddRef discipline lives in CDSLModel::FBind (it AddRefs the
//		artifact it stores); the matcher hands raw pointers to FBind.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLMatcher_H
#define GPOPT_CDSLMatcher_H

#include "gpos/base.h"

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

class COrderSpec;

//---------------------------------------------------------------------------
//	@class:
//		CDSLMatcher
//
//	@doc:
//		Recursive structural matcher (template CDSLOp tree <-> live CExpression).
//		Stateless apart from the pool it allocates transient work in; safe to
//		construct per match attempt.
//---------------------------------------------------------------------------
class CDSLMatcher
{
private:
	CMemoryPool *m_mp;
	// Complete rule owning the source template. Optional for low-level matcher
	// tests, but present in the rule engine so operator matchers can honor
	// source-side constraints while exploring ambiguous bindings.
	const CDSLRule *m_prule;
	mutable ULONG m_ulMatchDepth;
	mutable ULONG m_ulFailureDepth;
	mutable EDslOpKind m_edslopFailureExpected;
	mutable const CHAR *m_szFailureActual;
	mutable BOOL m_fHasFailure;
	mutable const CDSLOp *m_failedContextFilter = nullptr;
	const CDSLOp *m_inputFirstFilter = nullptr;

	BOOL FMatchInternal(const CDSLOp *pop, CExpression *pexpr,
						CDSLModel *pmodel) const;

	BOOL FMatchFilter(const CDSLOp *pop, CExpression *pexpr, CDSLModel *pmodel) const;

	// Input<t>: bind the single table symbol to the whole subtree (any
	// logical relational subtree qualifies; its specific operator is opaque).
	BOOL FMatchInput(const CDSLOp *pop, CExpression *pexpr,
					 CDSLModel *pmodel) const;

	// Empty<t>: match an actual zero-row ConstTableGet and bind its schema
	// carrier to the table symbol.
	BOOL FMatchEmpty(const CDSLOp *pop, CExpression *pexpr,
					 CDSLModel *pmodel) const;

	// match the DSL op's relational children positionally against pexpr's leading
	// children (scalar children of pexpr come after and are consumed by symbol
	// binding, not here).
	BOOL FMatchChildren(const CDSLOp *pop, CExpression *pexpr,
						CDSLModel *pmodel) const;

	// Sort/Limit share CLogicalLimit in ORCA. Match the standalone forms and
	// virtually split a fused node into Limit(Sort(child)).
	BOOL FMatchOrderLimit(const CDSLOp *pop, CExpression *pexpr,
						 CDSLModel *pmodel) const;
	BOOL FMatchSortView(const CDSLOp *popSort, CExpression *pexprChild,
						  const COrderSpec *pos, CDSLModel *pmodel) const;

	// Bind a SequenceProject without flattening its per-window order/frame
	// arrays. Partition columns are exposed as Attrs; the remaining metadata is
	// preserved as opaque, equality-comparable artifacts.
	BOOL FMatchWindow(const CDSLOp *pop, CExpression *pexpr,
					 CDSLModel *pmodel) const;
	BOOL FMatchRowNumber(const CDSLOp *pop, CExpression *pexpr,
						CDSLModel *pmodel) const;

public:
	CDSLMatcher(const CDSLMatcher &) = delete;

	static BOOL FMayMatchPredicate(const CDSLRule *rule, const CDSLOp *root, CExpression *expr);
	static BOOL FCanInlineCTEAnchor(CExpressionHandle &handle);

	explicit CDSLMatcher(CMemoryPool *mp, const CDSLRule *prule = nullptr)
		: m_mp(mp),
		  m_prule(prule),
		  m_ulMatchDepth(0),
		  m_ulFailureDepth(0),
		  m_edslopFailureExpected(EdslopSentinel),
		  m_szFailureActual(nullptr),
		  m_fHasFailure(false)
	{
		GPOS_ASSERT(nullptr != mp);
	}

	const CDSLRule *
	Prule() const
	{
		return m_prule;
	}

	// Match a complete rule using a fresh owned model, including on rejection.
	BOOL FMatchSource(CExpression *source, CDSLModel **model);

	// match one DSL op subtree against one live expression, populating pmodel.
	// Returns true iff the whole subtree matched and every symbol bound
	// consistently (FBind rejects incompatible re-binds -> equality classes).
	BOOL FMatch(const CDSLOp *pop, CExpression *pexpr, CDSLModel *pmodel) const;
	// Match one complete native predicate; binding rules retain its scalar tree.
	BOOL FMatchPredicate(const CDSLSymbol *symbol, CExpression *expression,
						 CDSLModel *model) const;
	// Typed SELECT lists and scalar values use the same recursive bindings.
	BOOL FMatchExpression(const CDSLSymbol *symbol, CExpression *expression,
						  CDSLModel *model) const;
	BOOL FHasFailure() const { return m_fHasFailure; }
	ULONG UlFailureDepth() const { return m_ulFailureDepth; }
	EDslOpKind EdslopFailureExpected() const
	{
		return m_edslopFailureExpected;
	}
	const CHAR *SzFailureActual() const { return m_szFailureActual; }
};
}  // namespace gpopt

#endif	// !GPOPT_CDSLMatcher_H
