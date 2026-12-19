//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRulePrefixIndex.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRulePrefixIndex.h"

#include "gpopt/base/COptCtxt.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CPatternTree.h"
#include "gpopt/search/CBinding.h"
#include "gpopt/search/CGroupExpression.h"
#include "gpopt/search/CGroupProxy.h"
#include "gpos/common/CAutoRef.h"

#include <unordered_set>

using namespace gpopt;

namespace
{
BOOL
FEqualBindings(CExpression *left, CExpression *right)
{
	return left->Matches(right);
}

// Keep the ordered Matches contract: commuted inputs are distinct bindings.
// This set only borrows trees; the result array keeps their discovery order.
using BindingSet = std::unordered_set<CExpression *,
	decltype(&CExpression::HashValue), decltype(&FEqualBindings)>;

BOOL
FCompensationChainEndsInLeftApply(const CDSLOp *pop)
{
	while (nullptr != pop &&
		   (EdslopProj == pop->Edslop() || EdslopAgg == pop->Edslop()) &&
		   1 == pop->UlChildren())
	{
		pop = (*pop)[0];
	}
	return nullptr != pop && EdslopLeftOuterApply == pop->Edslop();
}
}  // namespace

CDSLRulePrefixIndex::SExactEdge::~SExactEdge()
{
	GPOS_DELETE(m_pnodeChild);
}

CDSLRulePrefixIndex::SNode::SNode(CMemoryPool *mp)
	: m_pdrgpedgeExact(GPOS_NEW(mp) SExactEdgeArray(mp)),
	  m_pnodeInput(nullptr),
	  m_pdrgpentry(GPOS_NEW(mp) SRuleEntryArray(mp))
{
}

CDSLRulePrefixIndex::SNode::~SNode()
{
	m_pdrgpedgeExact->Release();
	GPOS_DELETE(m_pnodeInput);
	m_pdrgpentry->Release();
}

CDSLRulePrefixIndex::CDSLRulePrefixIndex(CMemoryPool *mp)
	: m_mp(mp),
	  m_pnodeRoot(nullptr),
	  m_ulNodes(0),
	  m_ulRules(0),
	  m_ulFallbackRules(0),
	  m_fFollowDSLSelectAlternatives(false)
{
	GPOS_ASSERT(nullptr != mp);
	m_pnodeRoot = PnodeNew();
}

CDSLRulePrefixIndex::~CDSLRulePrefixIndex()
{
	GPOS_DELETE(m_pnodeRoot);
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeNew()
{
	m_ulNodes++;
	return GPOS_NEW(m_mp) SNode(m_mp);
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeInput(SNode *pnode)
{
	GPOS_ASSERT(nullptr != pnode);
	if (nullptr == pnode->m_pnodeInput)
	{
		pnode->m_pnodeInput = PnodeNew();
	}
	return pnode->m_pnodeInput;
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeExact(SNode *pnode,
								 COperator::EOperatorId eopid,
								 ULONG ulChildren,
								 ULONG ulAdapterFlags)
{
	GPOS_ASSERT(nullptr != pnode);
	for (ULONG ul = 0; ul < pnode->m_pdrgpedgeExact->Size(); ul++)
	{
		SExactEdge *pedge = (*pnode->m_pdrgpedgeExact)[ul];
		if (eopid == pedge->m_eopid && ulChildren == pedge->m_ulChildren &&
			ulAdapterFlags == pedge->m_ulAdapterFlags)
		{
			return pedge->m_pnodeChild;
		}
	}

	SNode *pnodeChild = PnodeNew();
	pnode->m_pdrgpedgeExact->Append(
		GPOS_NEW(m_mp)
			SExactEdge(eopid, ulChildren, ulAdapterFlags, pnodeChild));
	return pnodeChild;
}

BOOL
CDSLRulePrefixIndex::FStructurallyExact(const CDSLOp *pop)
{
	GPOS_ASSERT(nullptr != pop);
	switch (pop->Edslop())
	{
		case EdslopInput:
		case EdslopInnerJoin:
		case EdslopLeftJoin:
		case EdslopFullJoin:
		case EdslopUnion:
		case EdslopIntersect:
		case EdslopExcept:
		case EdslopProjectSet:
		case EdslopCompute:
		case EdslopEmpty:
		case EdslopSemiJoin:
		case EdslopSemiApply:
		case EdslopAntiJoin:
		case EdslopAntiApply:
		case EdslopAntiJoinNotIn:
		case EdslopAntiApplyNotIn:
		case EdslopInnerApply:
		case EdslopLeftOuterApply:
		case EdslopWindowRows:
		case EdslopWindowFrame:
		case EdslopRowNumber:
		case EdslopMaxOneRow:
		case EdslopAssertMaxOneRow:
		case EdslopCTEConsumer:
		case EdslopCTEAnchor:
			return true;

		// These matchers expose one or more virtual/normalized views whose live
		// tree is not necessarily the literal DSL tree. Ending the prefix here is
		// the general adapter boundary; the full matcher still sees the rule.
		case EdslopFilter:
		case EdslopInSubFilter:
		case EdslopExists:
		case EdslopNotExists:
		case EdslopAny:
		case EdslopAll:
		case EdslopProj:
		case EdslopAgg:
		case EdslopSort:
		case EdslopLimit:
		case EdslopSentinel:
			return false;
	}
	return false;
}

BOOL
CDSLRulePrefixIndex::FInspectUnionTail(COperator::EOperatorId op, ULONG arity,
									   ULONG child, const SNode *state)
{
	return 1 == child && 2 < arity && 0 < state->m_pdrgpedgeExact->Size() &&
		(COperator::EopLogicalUnion == op || COperator::EopLogicalUnionAll == op);
}

BOOL
CDSLRulePrefixIndex::FEdgeMatchesOperator(const SExactEdge *pedge,
									  COperator *pop,
									  BOOL fGbAggHasSubquery)
{
	const BOOL fDedupAggView =
		COperator::EopLogicalGbAgg == pedge->m_eopid &&
		COperator::EopLogicalGbAggDeduplicate == pop->Eopid();
	// Filter-context NOT IN is lowered directly to the correlated carrier. Both
	// carriers implement the same DSL AntiApplyNotIn semantics; the matcher
	// normalizes their different stored-predicate polarity.
	const BOOL fCorrelatedNotInApplyView =
		COperator::EopLogicalLeftAntiSemiApplyNotIn == pedge->m_eopid &&
		COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn == pop->Eopid();
	// LeftSemiApplyIn is the tagged live form of DSL SemiApply. Mirror the
	// shared Join matcher so the trie can keep inspecting its child groups.
	const BOOL fSemiApplyView =
		COperator::EopLogicalLeftSemiApply == pedge->m_eopid &&
		(COperator::EopLogicalLeftSemiCorrelatedApply == pop->Eopid() ||
		 COperator::EopLogicalLeftSemiApplyIn == pop->Eopid() ||
		 COperator::EopLogicalLeftSemiCorrelatedApplyIn == pop->Eopid());
	const BOOL fAntiApplyView =
		COperator::EopLogicalLeftAntiSemiApply == pedge->m_eopid &&
		COperator::EopLogicalLeftAntiSemiCorrelatedApply == pop->Eopid();
	const BOOL fCorrelatedJoinApplyView =
		(COperator::EopLogicalInnerApply == pedge->m_eopid &&
		 COperator::EopLogicalInnerCorrelatedApply == pop->Eopid()) ||
		(COperator::EopLogicalLeftOuterApply == pedge->m_eopid &&
		 COperator::EopLogicalLeftOuterCorrelatedApply == pop->Eopid());
	if (pedge->m_eopid != pop->Eopid() &&
		!fDedupAggView && !fCorrelatedNotInApplyView &&
		!fSemiApplyView && !fAntiApplyView && !fCorrelatedJoinApplyView)
	{
		return false;
	}
	if (0 != (pedge->m_ulAdapterFlags &
			  SExactEdge::EafGbAggHasSubquery) &&
		!fGbAggHasSubquery)
	{
		return false;
	}
	if (0 == (pedge->m_ulAdapterFlags &
			  (SExactEdge::EafGbAggGlobal |
			   SExactEdge::EafGbAggHasSubquery)))
	{
		return true;
	}

	CLogicalGbAgg *popGbAgg = CLogicalGbAgg::PopConvert(pop);
	return (0 == (pedge->m_ulAdapterFlags &
				  SExactEdge::EafGbAggGlobal) ||
			COperator::EgbaggtypeGlobal == popGbAgg->Egbaggtype());
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeInsertOp(SNode *pnode, const CDSLOp *pop,
								   BOOL fSourceRoot, BOOL *pfComplete,
								   ULONG ulAdapterFlags, BOOL fLiteral, BOOL fFilterViews,
								   SNode **directAggregate, BOOL followAggregates)
{
	GPOS_ASSERT(nullptr != pnode);
	GPOS_ASSERT(nullptr != pop);
	GPOS_ASSERT(nullptr != pfComplete);

	// The exact matcher still exposes a fused ORCA order/limit as two DSL
	// nodes. Compile that representation once, including below other roots.
	if (fLiteral && EdslopLimit == pop->Edslop() &&
		1 == pop->UlChildren() && EdslopSort == (*pop)[0]->Edslop() &&
		1 == (*pop)[0]->UlChildren())
	{
		SNode *limit = PnodeExact(pnode, COperator::EopLogicalLimit, 1);
		return PnodeInsertOp(limit, (*(*pop)[0])[0], false, pfComplete,
			0, true /*literal*/, fFilterViews, directAggregate, followAggregates);
	}

	// Root-level adapters still have a stable physical prefix in their direct
	// shell. Compile that prefix, then continue into the relation view which the
	// corresponding matcher exposes. Routed shells were already rejected by the
	// bucket/root identity check in Insert().
	if (fSourceRoot && EdslopFilter == pop->Edslop())
	{
		const CDSLOp *popBase = pop;
		while (EdslopFilter == popBase->Edslop() &&
			   1 == popBase->UlChildren())
		{
			popBase = (*popBase)[0];
		}
		if (EdslopLeftOuterApply == popBase->Edslop())
		{
			// A value subquery below a general boolean expression is still encoded
			// in the live Select predicate before Select2Apply.  Its production
			// view is Filter(Apply), so the Apply is not a physical child that the
			// prefix can inspect yet.  Index the stable Select shell only and leave
			// the complete Filter/Apply validation to the Filter matcher.  This is
			// the Filter counterpart of the Project(Apply) adapter below.
			*pfComplete = false;
			return PnodeExact(
				pnode, COperator::EopLogicalSelect, 0 /*relational children*/);
		}
		SNode *pnodeCurrent = PnodeExact(
			pnode, COperator::EopLogicalSelect, 1 /*relational child*/);
		return PnodeInsertOp(pnodeCurrent, popBase, false, pfComplete);
	}

	if (fSourceRoot && EdslopProj == pop->Edslop() &&
		1 == pop->UlChildren())
	{
		const EDslOpKind edslopChild = (*pop)[0]->Edslop();
		const CDSLOp *popAfterProjectChain = (*pop)[0];
		while (EdslopProj == popAfterProjectChain->Edslop() &&
			   1 == popAfterProjectChain->UlChildren())
		{
			popAfterProjectChain = (*popAfterProjectChain)[0];
		}
		if (!pop->FDistinct() &&
			(EdslopInnerApply == popAfterProjectChain->Edslop() ||
			 EdslopLeftOuterApply == popAfterProjectChain->Edslop()))
		{
			// A pre-unnest Project has the Apply and any compensation Project
			// encoded in its scalar project list, not in its live relational child.
			// Index only the stable Project root for this Apply-terminated Project
			// chain; the shared match view remains the complete semantic gate. Using
			// zero relational children also gives memo binding construction a valid
			// witness instead of consuming the not-yet-materialized chain.
			*pfComplete = false;
			return PnodeExact(pnode, pop->Eopid(), 0);
		}

		ULONG ulAdapterFlags = SExactEdge::EafNone;
		if (pop->FDistinct())
		{
			// Minimal grouping only blocks rules which eliminate the dedup root.
			// The trie cannot decide that from the source prefix; let the full
			// matcher inspect the target while retaining the stable Global gate.
			ulAdapterFlags |= SExactEdge::EafGbAggGlobal;
		}
		else
		{
			if (EdslopLimit != edslopChild && EdslopSort != edslopChild)
			{
				ulAdapterFlags |= SExactEdge::EafProjectPeelLimit;
			}
			if (EdslopInput != edslopChild && EdslopProj != edslopChild &&
				EdslopAgg != edslopChild)
			{
				ulAdapterFlags |= SExactEdge::EafProjectPeelAgg;
			}
		}
		SNode *pnodeCurrent =
			PnodeExact(pnode, pop->Eopid(), 1, ulAdapterFlags);
		return PnodeInsertOp(pnodeCurrent, (*pop)[0], false, pfComplete);
	}

	if (fSourceRoot && EdslopAgg == pop->Edslop() &&
		1 == pop->UlChildren())
	{
		if (FCompensationChainEndsInLeftApply((*pop)[0]))
		{
			// Before GbAgg2Apply, a subquery in an aggregate argument is encoded
			// in the scalar project list, not in the live relational child.  Index
			// the stable aggregate shell and let CDSLAggMatcher validate the exact
			// Apply, Project and aggregate compensation chain named by the rule.
			*pfComplete = false;
			return PnodeExact(pnode, COperator::EopLogicalGbAgg,
							  0 /*relational children*/,
							  SExactEdge::EafGbAggGlobal |
								  SExactEdge::EafGbAggHasSubquery);
		}
		// A real aggregate remains the same DSL operator when ORCA annotates a
		// Global GbAgg with a minimal grouping set before memo insertion.  Unlike
		// Proj* (the empty aggregate-list/dedup view), matching Agg does not delete
		// the grouping operator, so the annotation is not a semantic eligibility
		// gate.  The target builder conservatively recreates the full grouping set
		// and lets ORCA derive any valid minimal set for the rewritten child.
		SNode *pnodeCurrent =
			PnodeExact(pnode, COperator::EopLogicalGbAgg, 1,
					   SExactEdge::EafGbAggGlobal);
		return PnodeInsertOp(pnodeCurrent, (*pop)[0], false, pfComplete);
	}

	// At any depth, existential/quantified relations can be scalar subqueries
	// or tagged native Apply carriers. Their matchers own this boundary;
	// one literal operator would lose valid bindings (including correlated ones).
	const BOOL subqueryView = EdslopAny == pop->Edslop() || EdslopAll == pop->Edslop() ||
		(EdslopInSubFilter == pop->Edslop() && 1 == pop->Pdrgpsym()->Size()) ||
		((EdslopExists == pop->Edslop() || EdslopNotExists == pop->Edslop()) &&
		 0 == pop->Pdrgpsym()->Size());
	// Agg retains its optional Select-over-GbAgg HAVING representation even
	// with explicit bindings. It is not a literal one-node physical prefix.
	// Keep the adapter prefix and also bind the input of a direct Global GbAgg
	// when the template inspects it. Its matching alternative may be in the memo.
	// The direct aggregate path can inspect nested memo alternatives. The
	// adapter prefix is registered separately for Select-over-GbAgg (HAVING).
	if (followAggregates && EdslopAgg == pop->Edslop() && 1 == pop->UlChildren())
	{
		SNode *group = PnodeExact(pnode, COperator::EopLogicalGbAgg, 1,
								 SExactEdge::EafGbAggGlobal);
		return PnodeInsertOp(group, (*pop)[0], false, pfComplete, 0,
							 fLiteral, fFilterViews, nullptr, true);
	}
	if (nullptr != directAggregate && EdslopAgg == pop->Edslop() &&
		1 == pop->UlChildren() && EdslopInput != (*pop)[0]->Edslop())
	{
		*directAggregate = PnodeExact(pnode, COperator::EopLogicalGbAgg, 1,
									  SExactEdge::EafGbAggGlobal);
	}
	if (subqueryView || EdslopAgg == pop->Edslop() ||
		(fFilterViews && EdslopFilter == pop->Edslop()) ||
		(!fLiteral && !FStructurallyExact(pop)))
	{
		*pfComplete = false;
		return pnode;
	}

	if (EdslopInput == pop->Edslop())
	{
		*pfComplete = true;
		return PnodeInput(pnode);
	}

	// Explicit keyed membership and predicate existence are decorrelated
	// SemiJoins, unlike the scalar/tagged-Apply existential forms.
	const COperator::EOperatorId eopid =
		((EdslopInSubFilter == pop->Edslop() && 5 == pop->Pdrgpsym()->Size()) ||
		 (EdslopExists == pop->Edslop() && 3 == pop->Pdrgpsym()->Size()))
			? COperator::EopLogicalLeftSemiJoin : pop->Eopid();
	if (COperator::EopSentinel == eopid)
	{
		*pfComplete = false;
		return pnode;
	}

	if (fLiteral && EdslopProj == pop->Edslop() && pop->FDistinct())
	{
		ulAdapterFlags |= SExactEdge::EafGbAggGlobal;
		if (3 == pop->Pdrgpsym()->Size() && EdslopInput != (*pop)[0]->Edslop())
			ulAdapterFlags |= SExactEdge::EafGbAggPeelProject;
	}
	SNode *pnodeCurrent =
		PnodeExact(pnode, eopid, pop->UlChildren(), ulAdapterFlags);
	for (ULONG ul = 0; ul < pop->UlChildren(); ul++)
	{
		BOOL fChildComplete = false;
		pnodeCurrent =
			PnodeInsertOp(pnodeCurrent, (*pop)[ul], false, &fChildComplete,
						 0, fLiteral, fFilterViews, directAggregate, followAggregates);
		if (!fChildComplete)
		{
			*pfComplete = false;
			return pnodeCurrent;
		}
	}

	*pfComplete = true;
	return pnodeCurrent;
}

void
CDSLRulePrefixIndex::Insert(CDSLRule *prule, ULONG ulOrdinal,
							 COperator::EOperatorId eopidBucket)
{
	GPOS_ASSERT(nullptr != prule);
	m_ulRules++;

	const CDSLOp *popRoot = prule->PfragSrc()->PopRoot();
	SNode *pnodeTerminal = m_pnodeRoot;
	BOOL fComplete = false;

	// A rule routed to a different shell is handled through a representation
	// adapter. Its literal source root is not a necessary prefix in this bucket.
	const BOOL fDedupAggView =
		EdslopProj == popRoot->Edslop() && popRoot->FDistinct() &&
		COperator::EopLogicalGbAggDeduplicate == eopidBucket;
	const BOOL fCorrelatedNotInApplyView =
		EdslopAntiApplyNotIn == popRoot->Edslop() &&
		COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn == eopidBucket;
	const BOOL fSemiApplyView =
		EdslopSemiApply == popRoot->Edslop() &&
		2 == popRoot->UlChildren() &&
		EdslopFilter == (*popRoot)[1]->Edslop() &&
		(COperator::EopLogicalLeftSemiCorrelatedApply == eopidBucket ||
		 COperator::EopLogicalLeftSemiApplyIn == eopidBucket ||
		 COperator::EopLogicalLeftSemiCorrelatedApplyIn == eopidBucket);
	const BOOL fAntiApplyView =
		EdslopAntiApply == popRoot->Edslop() &&
		2 == popRoot->UlChildren() &&
		EdslopFilter == (*popRoot)[1]->Edslop() &&
		COperator::EopLogicalLeftAntiSemiCorrelatedApply == eopidBucket;
	m_fFollowDSLSelectAlternatives =
		m_fFollowDSLSelectAlternatives || fSemiApplyView || fAntiApplyView;
	const BOOL fCorrelatedApply =
		(EdslopInnerApply == popRoot->Edslop() &&
		 COperator::EopLogicalInnerCorrelatedApply == eopidBucket) ||
		(EdslopLeftOuterApply == popRoot->Edslop() &&
		 COperator::EopLogicalLeftOuterCorrelatedApply == eopidBucket) ||
		(EdslopSemiApply == popRoot->Edslop() &&
		 COperator::EopLogicalLeftSemiCorrelatedApply == eopidBucket) ||
		(EdslopAntiApply == popRoot->Edslop() &&
		 COperator::EopLogicalLeftAntiSemiCorrelatedApply == eopidBucket);
	if ((popRoot->Eopid() == eopidBucket || fCorrelatedApply) &&
		prule->FUsesTypedBindings())
	{
		// Retain literal relational levels, including Filters below both Join
		// branches, but honor operators with multiple native representations.
		// Pure references stop at Filter view boundaries without changing the
		// exact adapters of other operators (e.g. Proj* and fused Limit/Sort).
		// In its direct Select bucket, even a target-only binding matches the
		// actual root Filter. Nested Filters may still use representation views.
		const CDSLOp *prefix = popRoot;
		if (EdslopFilter == popRoot->Edslop() &&
			!prule->Pexprdefs()->FHasMatchBindings())
		{
			pnodeTerminal = PnodeExact(pnodeTerminal, COperator::EopLogicalSelect, 1);
			prefix = (*popRoot)[0];
		}
		SNode *directAggregate = nullptr;
		SNode *start = pnodeTerminal;
		pnodeTerminal = PnodeInsertOp(start, prefix, false,
			&fComplete, 0, true /*literal*/,
			!prule->Pexprdefs()->FHasMatchBindings(), &directAggregate);
		if (nullptr != directAggregate)
		{
			directAggregate->m_pdrgpentry->Append(
				GPOS_NEW(m_mp) SRuleEntry(prule, ulOrdinal));
			SNode *inspected = PnodeInsertOp(start, prefix, false, &fComplete, 0,
				true, !prule->Pexprdefs()->FHasMatchBindings(), nullptr, true);
			if (inspected != directAggregate && inspected != pnodeTerminal)
				inspected->m_pdrgpentry->Append(GPOS_NEW(m_mp) SRuleEntry(prule, ulOrdinal));
		}
	}
	else if (popRoot->Eopid() == eopidBucket || fDedupAggView ||
			 fCorrelatedNotInApplyView || fSemiApplyView || fAntiApplyView)
	{
		pnodeTerminal = PnodeInsertOp(m_pnodeRoot, popRoot, true, &fComplete);
	}

	if (m_pnodeRoot == pnodeTerminal)
	{
		m_ulFallbackRules++;
	}
	pnodeTerminal->m_pdrgpentry->Append(
		GPOS_NEW(m_mp) SRuleEntry(prule, ulOrdinal));
}

BOOL
CDSLRulePrefixIndex::FRuleAvailable(const SRuleEntry *pentry)
{
	GPOS_ASSERT(nullptr != pentry);
	COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
	if (nullptr == poctxt)
	{
		return true;
	}

	const ULONG ulSourceLine = pentry->m_prule->UlSourceLine();
	const ULONG ulRuleId =
		0 == ulSourceLine ? pentry->m_ulOrdinal + 1 : ulSourceLine;
	if (!poctxt->FDSLAlternativeBudgetExhausted(ulRuleId))
	{
		return true;
	}

	poctxt->RecordDSLRuleBudgetSkip(ulRuleId);
	return false;
}

BOOL
CDSLRulePrefixIndex::FNodeHasAvailableTerminal(const SNode *pnode)
{
	for (ULONG ul = 0; ul < pnode->m_pdrgpentry->Size(); ul++)
	{
		if (FRuleAvailable((*pnode->m_pdrgpentry)[ul]))
		{
			return true;
		}
	}
	return false;
}

BOOL
CDSLRulePrefixIndex::FNodeHasAvailableRule(const SNode *pnode)
{
	if (FNodeHasAvailableTerminal(pnode))
	{
		return true;
	}
	if (nullptr != pnode->m_pnodeInput &&
		FNodeHasAvailableRule(pnode->m_pnodeInput))
	{
		return true;
	}
	for (ULONG ul = 0; ul < pnode->m_pdrgpedgeExact->Size(); ul++)
	{
		if (FNodeHasAvailableRule(
				(*pnode->m_pdrgpedgeExact)[ul]->m_pnodeChild))
		{
			return true;
		}
	}
	return false;
}

void
CDSLRulePrefixIndex::AppendAvailableEntries(
	const SNode *pnode,
	CDynamicPtrArray<const SRuleEntry, CleanupNULL> *pdrgpentry)
{
	for (ULONG ul = 0; ul < pnode->m_pdrgpentry->Size(); ul++)
	{
		const SRuleEntry *pentry = (*pnode->m_pdrgpentry)[ul];
		if (FRuleAvailable(pentry))
		{
			pdrgpentry->Append(pentry);
		}
	}
}

void
CDSLRulePrefixIndex::MatchOne(
	CMemoryPool *mp, const SNode *pnode, CExpression *pexpr,
	CDynamicPtrArray<const SRuleEntry, CleanupNULL> *pdrgpentry,
	SNodeArray *pdrgpnodeResult) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pnode);
	GPOS_ASSERT(nullptr != pexpr);

	// Input<t> consumes this complete subtree without looking at its root or
	// descendants. The next trie state therefore continues with the next sibling
	// token, not with any live child of this expression.
	if (nullptr != pnode->m_pnodeInput)
	{
		if (FNodeHasAvailableRule(pnode->m_pnodeInput))
		{
			AppendAvailableEntries(pnode->m_pnodeInput, pdrgpentry);
			pdrgpnodeResult->Append(pnode->m_pnodeInput);
		}
	}

	CAutoRef<CExpression> binarySet;
	for (ULONG ulEdge = 0; ulEdge < pnode->m_pdrgpedgeExact->Size(); ulEdge++)
	{
		const SExactEdge *pedge = (*pnode->m_pdrgpedgeExact)[ulEdge];
		const BOOL fGbAggHasSubquery =
			COperator::EopLogicalGbAgg == pexpr->Pop()->Eopid() &&
			2 == pexpr->Arity() && (*pexpr)[1]->DeriveHasSubquery();
		if (!FEdgeMatchesOperator(pedge, pexpr->Pop(),
							  fGbAggHasSubquery) ||
			pexpr->Arity() < pedge->m_ulChildren ||
			!FNodeHasAvailableRule(pedge->m_pnodeChild))
		{
			continue;
		}

		AppendAvailableEntries(pedge->m_pnodeChild, pdrgpentry);
		SNodeArray *pdrgpnodeCurrent = GPOS_NEW(mp) SNodeArray(mp);
		pdrgpnodeCurrent->Append(pedge->m_pnodeChild);

		for (ULONG ulChild = 0;
			 ulChild < pedge->m_ulChildren && 0 < pdrgpnodeCurrent->Size();
			 ulChild++)
		{
			SNodeArray *pdrgpnodeNext = GPOS_NEW(mp) SNodeArray(mp);
			for (ULONG ulState = 0; ulState < pdrgpnodeCurrent->Size();
				 ulState++)
			{
				const SNode *pnodeState = (*pdrgpnodeCurrent)[ulState];
				CExpression *pexprChild = (*pexpr)[ulChild];
				// A binary UNION template sees all remaining arms as one UNION ALL.
				if (FInspectUnionTail(pedge->m_eopid, pexpr->Arity(), ulChild, pnodeState))
				{
					if (nullptr == binarySet.Value())
						binarySet = CDSLMatchView::PexprBinarySetOp(mp, pexpr);
					if (nullptr != binarySet.Value())
						pexprChild = (*binarySet.Value())[1];
				}
				MatchOne(mp, pnodeState, pexprChild, pdrgpentry,
						 pdrgpnodeNext);

				// PostgreSQL may retain ORDER/LIMIT below a target-list Project,
				// whereas the DSL matcher exposes the relation below that shell.
				// Try every peeled level as an additional view; the ordinary matcher
				// still decides whether one is semantically admissible.
				if (0 == ulChild &&
					0 != (pedge->m_ulAdapterFlags &
						  SExactEdge::EafProjectPeelLimit))
				{
					CExpression *pexprPeeled = pexprChild;
					while (COperator::EopLogicalLimit ==
							   pexprPeeled->Pop()->Eopid() &&
						   3 == pexprPeeled->Arity())
					{
						pexprPeeled = (*pexprPeeled)[0];
						MatchOne(mp, pnodeState, pexprPeeled, pdrgpentry,
								 pdrgpnodeNext);
					}
				}

				// A Project directly over one canonical unsplit GbAgg may expose
				// the aggregate's relational input to a non-Agg DSL child.
				// Exact Proj* similarly exposes a complete SELECT list from its
				// immediate Project. Never discard that wrapper from the binding.
				if (0 == ulChild && 2 == pexprChild->Arity() &&
					((0 != (pedge->m_ulAdapterFlags & SExactEdge::EafProjectPeelAgg) &&
					  COperator::EopLogicalGbAgg == pexprChild->Pop()->Eopid()) ||
					 (0 != (pedge->m_ulAdapterFlags & SExactEdge::EafGbAggPeelProject) &&
					  COperator::EopLogicalProject == pexprChild->Pop()->Eopid())))
				{
					MatchOne(mp, pnodeState, (*pexprChild)[0], pdrgpentry,
							 pdrgpnodeNext);
				}
			}
			pdrgpnodeCurrent->Release();
			pdrgpnodeCurrent = pdrgpnodeNext;
		}

		pdrgpnodeResult->AppendArray(pdrgpnodeCurrent);
		pdrgpnodeCurrent->Release();
	}
}

INT
CDSLRulePrefixIndex::ICompareRuleEntries(const void *pvLeft,
									  const void *pvRight)
{
	const SRuleEntry *pentryLeft =
		*static_cast<const SRuleEntry *const *>(pvLeft);
	const SRuleEntry *pentryRight =
		*static_cast<const SRuleEntry *const *>(pvRight);
	if (pentryLeft->m_ulOrdinal < pentryRight->m_ulOrdinal)
	{
		return -1;
	}
	if (pentryLeft->m_ulOrdinal > pentryRight->m_ulOrdinal)
	{
		return 1;
	}
	return 0;
}

CDSLRuleArray *
CDSLRulePrefixIndex::PdrgpruleCandidates(CMemoryPool *mp,
									 CExpression *pexpr) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pexpr);

	using SRuleEntryConstArray =
		CDynamicPtrArray<const SRuleEntry, CleanupNULL>;
	SRuleEntryConstArray *pdrgpentry = GPOS_NEW(mp) SRuleEntryConstArray(mp);
	AppendAvailableEntries(m_pnodeRoot, pdrgpentry);

	SNodeArray *pdrgpnodeResult = GPOS_NEW(mp) SNodeArray(mp);
	MatchOne(mp, m_pnodeRoot, pexpr, pdrgpentry, pdrgpnodeResult);
	pdrgpnodeResult->Release();

	pdrgpentry->Sort(ICompareRuleEntries);
	CDSLRuleArray *pdrgprule = GPOS_NEW(mp) CDSLRuleArray(mp);
	CDSLRule *prulePrevious = nullptr;
	for (ULONG ul = 0; ul < pdrgpentry->Size(); ul++)
	{
		CDSLRule *prule = (*pdrgpentry)[ul]->m_prule;
		// A representation adapter can index multiple paths for the same rule.
		if (prule == prulePrevious)
		{
			continue;
		}
		prule->AddRef();
		pdrgprule->Append(prule);
		prulePrevious = prule;
	}
	pdrgpentry->Release();
	return pdrgprule;
}

CExpression *
CDSLRulePrefixIndex::PexprRepresentative(CMemoryPool *mp, CGroup *pgroup,
									 ULONG ulDepth, BOOL *firstComplete)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pgroup);

	CGroupProxy gp(pgroup);
	CGroupExpression *pgexpr = nullptr;
	if (pgroup->FScalar())
	{
		pgexpr = gp.PgexprFirst();
	}
	else
	{
		// Prefer a native/original alternative. DSL-produced alternatives are
		// semantically equivalent, but choosing them as opaque Input witnesses can
		// feed a rewrite back into itself and make attribution/order less stable.
		for (CGroupExpression *pgexprCurrent = gp.PgexprNextLogical(nullptr);
			 nullptr != pgexprCurrent;
			 pgexprCurrent = gp.PgexprNextLogical(pgexprCurrent))
		{
			if (nullptr == pgexpr)
			{
				pgexpr = pgexprCurrent;
			}
			if (!pgexprCurrent->FHasDSLProvenance())
			{
				if (firstComplete && pgexpr != pgexprCurrent) *firstComplete = false;
				pgexpr = pgexprCurrent;
				break;
			}
		}
	}
	GPOS_ASSERT(nullptr != pgexpr);
	return PexprRepresentative(mp, pgexpr, ulDepth, firstComplete);
}

CExpression *
CDSLRulePrefixIndex::PexprRepresentative(CMemoryPool *mp,
									 CGroupExpression *pgexpr, ULONG ulDepth, BOOL *firstComplete)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pgexpr);

	// Memo expressions are expected to form an acyclic child-group graph. Keep
	// a defensive ceiling: a group-bound leaf still carries the group's complete
	// derived relational properties and can be grafted into an xform result
	// without recursive memo insertion.
	if (128 <= ulDepth)
	{
		if (firstComplete && 0 != pgexpr->Arity()) *firstComplete = false;
		pgexpr->Pop()->AddRef();
		return GPOS_NEW(mp) CExpression(mp, pgexpr->Pop(), pgexpr);
	}

	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	for (ULONG ul = 0; ul < pgexpr->Arity(); ul++)
	{
		pdrgpexpr->Append(
			PexprRepresentative(mp, (*pgexpr)[ul], ulDepth + 1, firstComplete));
	}
	pgexpr->Pop()->AddRef();
	return GPOS_NEW(mp) CExpression(mp, pgexpr->Pop(), pgexpr, pdrgpexpr,
								  nullptr /*prpp*/, nullptr /*input_stats*/);
}

CExpressionArray *
CDSLRulePrefixIndex::PdrgpexprAdapterBindings(CMemoryPool *mp,
										  CGroup *pgroup, ULONG ulDepth)
{
	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	CGroupProxy gp(pgroup);
	if (pgroup->FScalar())
	{
		pdrgpexpr->Append(PexprRepresentative(mp, gp.PgexprFirst(), ulDepth));
		return pdrgpexpr;
	}
	// At the adapter boundary retain the established top-level behavior. Below
	// it, vary only DSL-produced Select alternatives plus one stable
	// representative. This is the normalized Filter chain inspected by adapter
	// matchers; native alternatives such as local/global Agg stages are optimizer
	// search state and must not be recombined into a new parent binding.
	if (0 < ulDepth)
	{
		pdrgpexpr->Append(PexprRepresentative(mp, pgroup, ulDepth));
	}
	BindingSet seen(0, CExpression::HashValue, FEqualBindings);
	if (0 < pdrgpexpr->Size()) seen.insert((*pdrgpexpr)[0]);

	for (CGroupExpression *pgexpr = gp.PgexprNextLogical(nullptr);
		 nullptr != pgexpr; pgexpr = gp.PgexprNextLogical(pgexpr))
	{
		if (0 < ulDepth &&
			(!pgexpr->FHasDSLProvenance() ||
			 COperator::EopLogicalSelect != pgexpr->Pop()->Eopid()))
		{
			continue;
		}
		CExpressionArray *pdrgpexprCurrent =
			PdrgpexprAdapterBindings(mp, pgexpr, ulDepth);
		for (ULONG ul = 0; ul < pdrgpexprCurrent->Size(); ul++)
		{
			CExpression *pexpr = (*pdrgpexprCurrent)[ul];
			if (seen.insert(pexpr).second)
			{
				pexpr->AddRef();
				pdrgpexpr->Append(pexpr);
			}
		}
		pdrgpexprCurrent->Release();
	}
	return pdrgpexpr;
}

CExpressionArray *
CDSLRulePrefixIndex::PdrgpexprAdapterBindings(CMemoryPool *mp,
										  CGroupExpression *pgexpr,
										  ULONG ulDepth)
{
	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	ULONG ulRelationalChildren = 0;
	ULONG ulRelationalChild = 0;
	for (ULONG ul = 0; ul < pgexpr->Arity(); ul++)
	{
		if (!(*pgexpr)[ul]->FScalar())
		{
			ulRelationalChild = ul;
			ulRelationalChildren++;
		}
	}

	if (COperator::EopLogicalSelect != pgexpr->Pop()->Eopid() ||
		1 != ulRelationalChildren || 128 <= ulDepth)
	{
		pdrgpexpr->Append(PexprRepresentative(mp, pgexpr, ulDepth));
		return pdrgpexpr;
	}

	CExpressionArray *pdrgpexprChildren = PdrgpexprAdapterBindings(
		mp, (*pgexpr)[ulRelationalChild], ulDepth + 1);
	for (ULONG ulBinding = 0; ulBinding < pdrgpexprChildren->Size();
		 ulBinding++)
	{
		CExpressionArray *pdrgpexprWrapper =
			GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG ulChild = 0; ulChild < pgexpr->Arity(); ulChild++)
		{
			if (ulChild == ulRelationalChild)
			{
				(*pdrgpexprChildren)[ulBinding]->AddRef();
				pdrgpexprWrapper->Append((*pdrgpexprChildren)[ulBinding]);
			}
			else
			{
				pdrgpexprWrapper->Append(
					PexprRepresentative(mp, (*pgexpr)[ulChild], ulDepth + 1));
			}
		}
		pgexpr->Pop()->AddRef();
		pdrgpexpr->Append(GPOS_NEW(mp) CExpression(
			mp, pgexpr->Pop(), pgexpr, pdrgpexprWrapper,
			nullptr /*prpp*/, nullptr /*input_stats*/));
	}
	pdrgpexprChildren->Release();
	return pdrgpexpr;
}

CDSLRulePrefixIndex::SBindingStateArray *
CDSLRulePrefixIndex::PdrgpstateConsumeGroup(CMemoryPool *mp,
										const SNode *pnode,
										CGroup *pgroup, BOOL opaqueOnly) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pnode);
	GPOS_ASSERT(nullptr != pgroup);

	SBindingStateArray *pdrgpstate = GPOS_NEW(mp) SBindingStateArray(mp);
	if (!FNodeHasAvailableRule(pnode))
	{
		return pdrgpstate;
	}

	// A terminal at a representation-adapter boundary consumes this complete
	// group. The routed SemiApplyIn view also follows DSL Select alternatives so
	// preceding Filter rewrites can compose; every other bucket retains only the
	// established top-level alternatives.
	if (FNodeHasAvailableTerminal(pnode))
	{
		if (m_fFollowDSLSelectAlternatives)
		{
			CExpressionArray *pdrgpexprAdapter =
				PdrgpexprAdapterBindings(mp, pgroup);
			for (ULONG ul = 0; ul < pdrgpexprAdapter->Size(); ul++)
			{
				CExpression *pexpr = (*pdrgpexprAdapter)[ul];
				pexpr->AddRef();
				pdrgpstate->Append(
					GPOS_NEW(mp) SBindingState(pnode, pexpr));
			}
			pdrgpexprAdapter->Release();
		}
		else
		{
			CGroupProxy gpTerminal(pgroup);
			if (pgroup->FScalar())
			{
				pdrgpstate->Append(GPOS_NEW(mp) SBindingState(
					pnode,
					PexprRepresentative(mp, gpTerminal.PgexprFirst())));
			}
			else
			{
				for (CGroupExpression *pgexpr =
						 gpTerminal.PgexprNextLogical(nullptr);
					 nullptr != pgexpr;
					 pgexpr = gpTerminal.PgexprNextLogical(pgexpr))
				{
					pdrgpstate->Append(GPOS_NEW(mp) SBindingState(
						pnode, PexprRepresentative(mp, pgexpr)));
				}
			}
		}
	}

	// Input consumes the entire equivalence group. Preserve each top-level memo
	// alternative because its group-expression identity affects safe duplicate-
	// group merging and therefore final plan selection. Descendants still use one
	// stable representative each, avoiding the recursive Cartesian product which
	// made CPatternTree binding unbounded.
	if (nullptr != pnode->m_pnodeInput &&
		FNodeHasAvailableRule(pnode->m_pnodeInput))
	{
		CGroupProxy gpInput(pgroup);
		if (pgroup->FScalar())
		{
			pdrgpstate->Append(GPOS_NEW(mp) SBindingState(
				pnode->m_pnodeInput,
				PexprRepresentative(mp, gpInput.PgexprFirst())));
		}
		else
		{
			for (CGroupExpression *pgexprInput =
					 gpInput.PgexprNextLogical(nullptr);
				 nullptr != pgexprInput;
				 pgexprInput = gpInput.PgexprNextLogical(pgexprInput))
			{
				pdrgpstate->Append(GPOS_NEW(mp) SBindingState(
					pnode->m_pnodeInput,
					PexprRepresentative(mp, pgexprInput)));
			}
		}
	}

	if (opaqueOnly)
		return pdrgpstate;

	CGroupProxy gp(pgroup);
	if (pgroup->FScalar())
	{
		CGroupExpression *pgexpr = gp.PgexprFirst();
		SBindingStateArray *pdrgpstateCurrent =
			PdrgpstateConsumeGExpr(mp, pnode, pgexpr);
		for (ULONG ul = 0; ul < pdrgpstateCurrent->Size(); ul++)
		{
			SBindingState *pstate = (*pdrgpstateCurrent)[ul];
			pstate->m_pexpr->AddRef();
			pdrgpstate->Append(GPOS_NEW(mp)
				SBindingState(pstate->m_pnode, pstate->m_pexpr));
		}
		pdrgpstateCurrent->Release();
		return pdrgpstate;
	}

	for (CGroupExpression *pgexpr = gp.PgexprNextLogical(nullptr);
		 nullptr != pgexpr; pgexpr = gp.PgexprNextLogical(pgexpr))
	{
		SBindingStateArray *pdrgpstateCurrent =
			PdrgpstateConsumeGExpr(mp, pnode, pgexpr);
		for (ULONG ul = 0; ul < pdrgpstateCurrent->Size(); ul++)
		{
			SBindingState *pstate = (*pdrgpstateCurrent)[ul];
			pstate->m_pexpr->AddRef();
			pdrgpstate->Append(GPOS_NEW(mp)
				SBindingState(pstate->m_pnode, pstate->m_pexpr));
		}
		pdrgpstateCurrent->Release();
	}
	return pdrgpstate;
}

void
CDSLRulePrefixIndex::AppendWrappedStates(
	CMemoryPool *mp, CGroupExpression *pgexprWrapper,
	SBindingStateArray *pdrgpstateInner,
	SBindingStateArray *pdrgpstateResult)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pgexprWrapper);
	GPOS_ASSERT(nullptr != pdrgpstateInner);
	GPOS_ASSERT(nullptr != pdrgpstateResult);

	for (ULONG ulState = 0; ulState < pdrgpstateInner->Size(); ulState++)
	{
		SBindingState *pstate = (*pdrgpstateInner)[ulState];
		CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
		pstate->m_pexpr->AddRef();
		pdrgpexpr->Append(pstate->m_pexpr);
		for (ULONG ulChild = 1; ulChild < pgexprWrapper->Arity(); ulChild++)
		{
			pdrgpexpr->Append(
				PexprRepresentative(mp, (*pgexprWrapper)[ulChild]));
		}
		pgexprWrapper->Pop()->AddRef();
		CExpression *pexpr = GPOS_NEW(mp) CExpression(
			mp, pgexprWrapper->Pop(), pgexprWrapper, pdrgpexpr,
			nullptr /*prpp*/, nullptr /*input_stats*/);
		pdrgpstateResult->Append(
			GPOS_NEW(mp) SBindingState(pstate->m_pnode, pexpr));
	}
}

CDSLRulePrefixIndex::SBindingStateArray *
CDSLRulePrefixIndex::PdrgpstateConsumeAdaptedChild(
	CMemoryPool *mp, const SNode *pnode, CGroup *pgroup,
	ULONG ulAdapterFlags) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pnode);
	GPOS_ASSERT(nullptr != pgroup);

	SBindingStateArray *pdrgpstateResult =
		PdrgpstateConsumeGroup(mp, pnode, pgroup);
	CGroupProxy gp(pgroup);
	for (CGroupExpression *pgexpr = gp.PgexprNextLogical(nullptr);
		 nullptr != pgexpr; pgexpr = gp.PgexprNextLogical(pgexpr))
	{
		if (0 != (ulAdapterFlags & SExactEdge::EafProjectPeelLimit) &&
			COperator::EopLogicalLimit == pgexpr->Pop()->Eopid() &&
			3 == pgexpr->Arity())
		{
			// Limit chains are one fused ORCA representation of nested DSL
			// Sort/Limit views. Recurse so every peeled depth remains visible.
			SBindingStateArray *pdrgpstateInner =
				PdrgpstateConsumeAdaptedChild(mp, pnode, (*pgexpr)[0],
					ulAdapterFlags);
			AppendWrappedStates(mp, pgexpr, pdrgpstateInner,
							pdrgpstateResult);
			pdrgpstateInner->Release();
		}

		if (2 == pgexpr->Arity() &&
			((0 != (ulAdapterFlags & SExactEdge::EafProjectPeelAgg) &&
			  COperator::EopLogicalGbAgg == pgexpr->Pop()->Eopid()) ||
			 (0 != (ulAdapterFlags & SExactEdge::EafGbAggPeelProject) &&
			  COperator::EopLogicalProject == pgexpr->Pop()->Eopid())))
		{
			SBindingStateArray *pdrgpstateInner =
				PdrgpstateConsumeGroup(mp, pnode, (*pgexpr)[0]);
			AppendWrappedStates(mp, pgexpr, pdrgpstateInner,
							pdrgpstateResult);
			pdrgpstateInner->Release();
		}
	}
	return pdrgpstateResult;
}

CDSLRulePrefixIndex::SBindingStateArray *
CDSLRulePrefixIndex::PdrgpstateConsumeGExpr(CMemoryPool *mp,
										const SNode *pnode,
										CGroupExpression *pgexpr, CExpression *view) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pnode);
	GPOS_ASSERT((nullptr != pgexpr) != (nullptr != view));
	COperator *op = view ? view->Pop() : pgexpr->Pop();
	const ULONG arity = view ? view->Arity() : pgexpr->Arity();
	CAutoRef<CExpression> binarySet;

	SBindingStateArray *pdrgpstateResult =
		GPOS_NEW(mp) SBindingStateArray(mp);
	// Only the UNION ALL suffix and its optional column-renaming Project
	// are synthetic. Their real leaves still select alternatives from the memo.
	if (view)
	{
		auto retain = [&](const SNode *state) {
			view->AddRef();
			pdrgpstateResult->Append(GPOS_NEW(mp) SBindingState(state, view));
		};
		if (FNodeHasAvailableTerminal(pnode))
			retain(pnode);
		if (pnode->m_pnodeInput && FNodeHasAvailableRule(pnode->m_pnodeInput))
			retain(pnode->m_pnodeInput);
	}

	BOOL fGbAggHasSubquery = false;
	if (COperator::EopLogicalGbAgg == op->Eopid() &&
		2 == arity)
	{
		CExpressionHandle exprhdl(mp);
		exprhdl.Attach(pgexpr);
		fGbAggHasSubquery = exprhdl.DeriveHasSubquery(1);
	}

	for (ULONG ulEdge = 0; ulEdge < pnode->m_pdrgpedgeExact->Size(); ulEdge++)
	{
		const SExactEdge *pedge = (*pnode->m_pdrgpedgeExact)[ulEdge];
		if (!FEdgeMatchesOperator(pedge, op,
							  fGbAggHasSubquery) ||
			arity < pedge->m_ulChildren ||
			!FNodeHasAvailableRule(pedge->m_pnodeChild))
		{
			continue;
		}

		SChildBindingStateArray *pdrgpstateChildren =
			GPOS_NEW(mp) SChildBindingStateArray(mp);
		pdrgpstateChildren->Append(GPOS_NEW(mp) SChildBindingState(
			pedge->m_pnodeChild, GPOS_NEW(mp) CExpressionArray(mp)));

		for (ULONG ulChild = 0;
			 ulChild < pedge->m_ulChildren &&
			 0 < pdrgpstateChildren->Size();
			 ulChild++)
		{
			SChildBindingStateArray *pdrgpstateNext =
				GPOS_NEW(mp) SChildBindingStateArray(mp);
			for (ULONG ulState = 0; ulState < pdrgpstateChildren->Size();
				 ulState++)
			{
				SChildBindingState *pstate = (*pdrgpstateChildren)[ulState];
				const ULONG ulProjectAdapterFlags =
					pedge->m_ulAdapterFlags &
					(SExactEdge::EafProjectPeelLimit |
					 SExactEdge::EafProjectPeelAgg |
					 SExactEdge::EafGbAggPeelProject);
				const SNode *state = pstate->m_pnode;
				auto append = [&](SBindingStateArray *pdrgpchild, CExpression *tail) {
					for (ULONG ulBinding = 0; ulBinding < pdrgpchild->Size();
						 ulBinding++)
					{
						SBindingState *pchild = (*pdrgpchild)[ulBinding];
						CExpressionArray *pdrgpexpr =
							GPOS_NEW(mp) CExpressionArray(mp);
						for (ULONG ulExisting = 0;
							 ulExisting < pstate->m_pdrgpexpr->Size(); ulExisting++)
						{
							CExpression *pexprExisting =
								(*pstate->m_pdrgpexpr)[ulExisting];
							pexprExisting->AddRef();
							pdrgpexpr->Append(pexprExisting);
						}
						if (tail)
						{
							// Return the original flat memo operator with its positional arms.
							for (ULONG arm = 0; arm < pchild->m_pexpr->Arity(); ++arm)
							{
								CExpression *bound = (*pchild->m_pexpr)[arm];
								if (0 == arm && !(*tail)[0]->Pgexpr() &&
									COperator::EopLogicalProject == (*tail)[0]->Pop()->Eopid())
									bound = (*bound)[0];
								bound->AddRef();
								pdrgpexpr->Append(bound);
							}
						}
						else
						{
							pchild->m_pexpr->AddRef();
							pdrgpexpr->Append(pchild->m_pexpr);
						}
						pdrgpstateNext->Append(GPOS_NEW(mp) SChildBindingState(
							pchild->m_pnode, pdrgpexpr));
					}
					pdrgpchild->Release();
				};
				CExpression *childView = view ? (*view)[ulChild] : nullptr;
				const BOOL inspectTail = FInspectUnionTail(op->Eopid(), arity, ulChild, state);
				if (inspectTail)
				{
					if (!binarySet.Value())
					{
						CAutoRef<CExpression> representative(
							view ? nullptr : PexprRepresentative(mp, pgexpr));
						binarySet = CDSLMatchView::PexprBinarySetOp(
							mp, view ? view : representative.Value());
					}
					if (binarySet.Value())
					{
						CExpression *tail = (*binarySet.Value())[1];
						append(PdrgpstateConsumeGExpr(mp, state, nullptr, tail), tail);
					}
					// A wildcard sharing this trie state retains its original arm alternatives.
					if (!FNodeHasAvailableTerminal(state) && !state->m_pnodeInput)
						continue;
				}
				if (childView && !childView->Pgexpr())
					append(PdrgpstateConsumeGExpr(mp, state, nullptr, childView), nullptr);
				else
				{
					CGroup *group = childView ? childView->Pgexpr()->Pgroup() : (*pgexpr)[ulChild];
					SBindingStateArray *matches =
						0 == ulChild && SExactEdge::EafNone != ulProjectAdapterFlags
							? PdrgpstateConsumeAdaptedChild(mp, state, group, ulProjectAdapterFlags)
							: PdrgpstateConsumeGroup(mp, state, group, inspectTail);
					append(matches, nullptr);
				}
			}
			pdrgpstateChildren->Release();
			pdrgpstateChildren = pdrgpstateNext;
		}

		for (ULONG ulState = 0; ulState < pdrgpstateChildren->Size();
			 ulState++)
		{
			SChildBindingState *pstate = (*pdrgpstateChildren)[ulState];
			for (ULONG ulChild = pstate->m_pdrgpexpr->Size(); ulChild < arity; ulChild++)
			{
				if (view)
				{
					(*view)[ulChild]->AddRef();
					pstate->m_pdrgpexpr->Append((*view)[ulChild]);
				}
				else
					pstate->m_pdrgpexpr->Append(PexprRepresentative(mp, (*pgexpr)[ulChild]));
			}
			op->AddRef();
			pstate->m_pdrgpexpr->AddRef();
			CExpression *pexpr = view ? GPOS_NEW(mp) CExpression(mp, op, pstate->m_pdrgpexpr)
				: GPOS_NEW(mp) CExpression(mp, op, pgexpr, pstate->m_pdrgpexpr,
				nullptr /*prpp*/, nullptr /*input_stats*/);
			pdrgpstateResult->Append(
				GPOS_NEW(mp) SBindingState(pstate->m_pnode, pexpr));
		}
		pdrgpstateChildren->Release();
	}
	return pdrgpstateResult;
}

CExpressionArray *
CDSLRulePrefixIndex::PdrgpexprBindings(CMemoryPool *mp,
									   CGroupExpression *pgexprRoot) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pgexprRoot);

	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	BindingSet seen(0, CExpression::HashValue, FEqualBindings);

	// Root-terminal entries are routed/fallback rules without a safe physical
	// prefix. Do not build their conservative witness after all such rules have
	// exhausted their configured alternative budget.
	const auto op = pgexprRoot->Pop()->Eopid();
	const BOOL emptyDistinct = (COperator::EopLogicalUnion == op ||
		COperator::EopLogicalIntersect == op || COperator::EopLogicalDifference == op) &&
		0 == CLogicalSetOp::PopConvert(pgexprRoot->Pop())->PdrgpcrOutput()->Size();
	BOOL firstComplete = false;
	if (0 == m_pnodeRoot->m_pdrgpentry->Size() ||
		FNodeHasAvailableTerminal(m_pnodeRoot))
	{
		firstComplete = true;
		CExpression *pexprRepresentative =
			PexprRepresentative(mp, pgexprRoot, 0, emptyDistinct ? &firstComplete : nullptr);
		pdrgpexpr->Append(pexprRepresentative);
		seen.insert(pexprRepresentative);
	}

	SBindingStateArray *pdrgpstate =
		PdrgpstateConsumeGExpr(mp, m_pnodeRoot, pgexprRoot);
	for (ULONG ul = 0; ul < pdrgpstate->Size(); ul++)
	{
		SBindingState *pstate = (*pdrgpstate)[ul];
		// A state without a terminal rule is only a partial prefix and must not
		// invoke the shell yet.
		if (!FNodeHasAvailableTerminal(pstate->m_pnode) ||
			!seen.insert(pstate->m_pexpr).second)
		{
			continue;
		}
		pstate->m_pexpr->AddRef();
		pdrgpexpr->Append(pstate->m_pexpr);
	}
	pdrgpstate->Release();
	// Empty-row set rewrites may stop reading early. Also offer the complete
	// first logical binding used by native demand checks. A preferred or
	// depth-limited Input can hide the evidence needed to accept that binding.
	if (emptyDistinct && !firstComplete && FNodeHasAvailableRule(m_pnodeRoot))
	{
		CAutoRef<CExpression> pattern(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternTree(mp)));
		CAutoRef<CExpression> first(CBinding().PexprExtract(mp, pgexprRoot, pattern.Value(), nullptr));
		if (first.Value() && seen.insert(first.Value()).second)
			pdrgpexpr->Append(first.Reset());
	}
	return pdrgpexpr;
}

// EOF
