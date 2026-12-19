//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRulePrefixIndex.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRulePrefixIndex.h"

#include "CDSLAggMatcher.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpos/common/CAutoRef.h"

using namespace gpopt;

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
	  m_rules(GPOS_NEW(mp) CDSLRuleArray(mp)),
	  m_ulFallbackRules(0),
	  m_fFollowDSLSelectAlternatives(false)
{
	GPOS_ASSERT(nullptr != mp);
	m_pnodeRoot = PnodeNew();
}

CDSLRulePrefixIndex::~CDSLRulePrefixIndex()
{
	GPOS_DELETE(m_pnodeRoot);
	m_rules->Release();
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
		case EdslopBind:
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
		if (CDSLAggMatcher::FCompensationChainEndsInLeftApply((*pop)[0]))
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
	prule->AddRef();
	m_rules->Append(prule);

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

// EOF
