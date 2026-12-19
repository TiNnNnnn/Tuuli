//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLPrefixBindings.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRulePrefixIndex.h"

#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CExpressionHandle.h"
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
}  // namespace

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
	const ULONG arity = pgexpr->Arity();
	if (0 == arity || 128 <= ulDepth)
	{
		if (firstComplete && 0 != arity) *firstComplete = false;
		pgexpr->Pop()->AddRef();
		return GPOS_NEW(mp) CExpression(mp, pgexpr->Pop(), pgexpr);
	}

	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp, arity);
	for (ULONG ul = 0; ul < arity; ul++)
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

void
CDSLRulePrefixIndex::AppendGroupStates(CMemoryPool *mp, const SNode *node,
									   CGroup *group, SBindingStateArray *states,
									   BOOL opaqueOnly) const
{
	GPOS_ASSERT(mp && node && group && states);
	if (!FNodeHasAvailableRule(node))
		return;

	CGroupProxy proxy(group);
	auto forEachAlternative = [&](auto visit) {
		if (group->FScalar())
			visit(proxy.PgexprFirst());
		else
			for (auto *expr = proxy.PgexprNextLogical(nullptr); expr;
				 expr = proxy.PgexprNextLogical(expr))
				visit(expr);
	};

	// A wildcard consumes a whole group. Keep every top-level alternative in
	// memo order, but only one stable representative below each alternative.
	auto appendOpaque = [&](const SNode *state) {
		forEachAlternative([&](CGroupExpression *expr) {
			states->Append(GPOS_NEW(mp) SBindingState(
				state, PexprRepresentative(mp, expr)));
		});
	};
	if (FNodeHasAvailableTerminal(node))
	{
		if (m_fFollowDSLSelectAlternatives)
		{
			// The SemiApplyIn adapter also follows nested DSL Selects.
			CAutoRef<CExpressionArray> bindings(PdrgpexprAdapterBindings(mp, group));
			for (ULONG i = 0; i < bindings->Size(); ++i)
			{
				CExpression *expr = (*bindings.Value())[i];
				expr->AddRef();
				states->Append(GPOS_NEW(mp) SBindingState(node, expr));
			}
		}
		else
			appendOpaque(node);
	}
	if (node->m_pnodeInput && FNodeHasAvailableRule(node->m_pnodeInput))
		appendOpaque(node->m_pnodeInput);

	if (!opaqueOnly && node->m_pdrgpedgeExact->Size())
		forEachAlternative([&](CGroupExpression *expr) {
			AppendGExprStates(mp, node, expr, states);
		});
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

void
CDSLRulePrefixIndex::AppendAdaptedChild(CMemoryPool *mp, const SNode *node,
									   CGroup *group, ULONG flags,
									   SBindingStateArray *states) const
{
	AppendGroupStates(mp, node, group, states);
	CGroupProxy proxy(group);
	for (auto *expr = proxy.PgexprNextLogical(nullptr); expr;
		 expr = proxy.PgexprNextLogical(expr))
	{
		const auto op = expr->Pop()->Eopid();
		const BOOL limit = (flags & SExactEdge::EafProjectPeelLimit) &&
			COperator::EopLogicalLimit == op && 3 == expr->Arity();
		const BOOL shell = 2 == expr->Arity() &&
			(((flags & SExactEdge::EafProjectPeelAgg) && COperator::EopLogicalGbAgg == op) ||
			 ((flags & SExactEdge::EafGbAggPeelProject) && COperator::EopLogicalProject == op));
		if (!limit && !shell)
			continue;

		// Only Sort/Limit views can peel a chain of nested wrappers.
		CAutoRef<SBindingStateArray> inner(GPOS_NEW(mp) SBindingStateArray(mp));
		if (limit)
			AppendAdaptedChild(mp, node, (*expr)[0], flags, inner.Value());
		else
			AppendGroupStates(mp, node, (*expr)[0], inner.Value());
		AppendWrappedStates(mp, expr, inner.Value(), states);
	}
}

void
CDSLRulePrefixIndex::AppendChildStates(
	CMemoryPool *mp, SChildBindingState *prefix, SBindingStateArray *matches,
	SChildBindingStateArray *next, CExpression *tail)
{
	for (ULONG i = 0; i < matches->Size(); ++i)
	{
		const SBindingState *match = (*matches)[i];
		// The last ordinary branch can extend the prefix in place. A synthetic
		// UNION suffix may still be followed by wildcard matches of the flat arm.
		CExpressionArray *children = prefix->m_pdrgpexpr;
		if (!tail && i + 1 == matches->Size())
			children->AddRef();
		else
		{
			children = GPOS_NEW(mp) CExpressionArray(mp);
			CUtils::AddRefAppend(children, prefix->m_pdrgpexpr);
		}

		if (tail)
		{
			// Restore the flat memo arms, stripping the synthetic column rename.
			for (ULONG arm = 0; arm < match->m_pexpr->Arity(); ++arm)
			{
				CExpression *bound = (*match->m_pexpr)[arm];
				if (0 == arm && !(*tail)[0]->Pgexpr() &&
					COperator::EopLogicalProject == (*tail)[0]->Pop()->Eopid())
					bound = (*bound)[0];
				bound->AddRef();
				children->Append(bound);
			}
		}
		else
		{
			match->m_pexpr->AddRef();
			children->Append(match->m_pexpr);
		}
		next->Append(GPOS_NEW(mp) SChildBindingState(match->m_pnode, children));
	}
	matches->Clear();
}

void
CDSLRulePrefixIndex::AppendGExprStates(CMemoryPool *mp, const SNode *pnode,
									   CGroupExpression *pgexpr,
									   SBindingStateArray *pdrgpstateResult,
									   CExpression *view) const
{
	GPOS_ASSERT(mp && pnode && pdrgpstateResult);
	GPOS_ASSERT((nullptr != pgexpr) != (nullptr != view));
	COperator *op = view ? view->Pop() : pgexpr->Pop();
	const ULONG arity = view ? view->Arity() : pgexpr->Arity();
	CAutoRef<CExpression> binarySet;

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

		const ULONG adapterFlags = pedge->m_ulAdapterFlags &
			(SExactEdge::EafProjectPeelLimit | SExactEdge::EafProjectPeelAgg |
			 SExactEdge::EafGbAggPeelProject);
		CAutoRef<SBindingStateArray> matches(GPOS_NEW(mp) SBindingStateArray(mp));
		auto *children = GPOS_NEW(mp) SChildBindingStateArray(mp);
		children->Append(GPOS_NEW(mp) SChildBindingState(
			pedge->m_pnodeChild, GPOS_NEW(mp) CExpressionArray(mp)));

		for (ULONG ulChild = 0; ulChild < pedge->m_ulChildren && children->Size(); ++ulChild)
		{
			auto *next = GPOS_NEW(mp) SChildBindingStateArray(mp);
			for (ULONG i = 0; i < children->Size(); ++i)
			{
				SChildBindingState *prefix = (*children)[i];
				const SNode *state = prefix->m_pnode;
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
						AppendGExprStates(mp, state, nullptr, matches.Value(), tail);
						AppendChildStates(mp, prefix, matches.Value(), next, tail);
					}
					// A wildcard sharing this trie state retains its original arm alternatives.
					if (!FNodeHasAvailableTerminal(state) && !state->m_pnodeInput)
						continue;
				}
				if (childView && !childView->Pgexpr())
					AppendGExprStates(mp, state, nullptr, matches.Value(), childView);
				else
				{
					CGroup *group = childView ? childView->Pgexpr()->Pgroup() : (*pgexpr)[ulChild];
					if (0 == ulChild && SExactEdge::EafNone != adapterFlags)
						AppendAdaptedChild(mp, state, group, adapterFlags, matches.Value());
					else
						AppendGroupStates(mp, state, group, matches.Value(), inspectTail);
				}
				AppendChildStates(mp, prefix, matches.Value(), next);
			}
			children->Release();
			children = next;
		}

		for (ULONG ulState = 0; ulState < children->Size();
			 ulState++)
		{
			SChildBindingState *pstate = (*children)[ulState];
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
		children->Release();
	}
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

	auto *pdrgpstate = GPOS_NEW(mp) SBindingStateArray(mp);
	AppendGExprStates(mp, m_pnodeRoot, pgexprRoot, pdrgpstate);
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
