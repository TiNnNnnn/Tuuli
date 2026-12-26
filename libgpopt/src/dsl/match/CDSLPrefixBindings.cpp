//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLPrefixBindings.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRulePrefixIndex.h"

#include "gpopt/base/CDrvdPropRelational.h"
#include "gpopt/base/CDrvdPropScalar.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CPatternTree.h"
#include "gpopt/search/CBinding.h"
#include "gpopt/search/CGroupExpression.h"
#include "gpopt/search/CGroupProxy.h"
#include "gpos/common/CAutoRef.h"
#include "naucrates/traceflags/traceflags.h"

#include <memory>
#include <unordered_set>

using namespace gpopt;

namespace
{
struct ReleaseRef
{
	void operator()(CRefCount *ref) const { ref->Release(); }
};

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

// Every branch owns one reference until it is moved into a parent or discarded.
template <class T>
struct CDSLRulePrefixIndex::SBinding
{
	const SNode *node;
	std::unique_ptr<T, ReleaseRef> value;

	SBinding(const SNode *node, T *value) : node(node), value(value) {}
};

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
									   CGroup *group, Bindings &states,
									   BOOL opaqueOnly, CExpression *witness, BOOL shareScans) const
{
	GPOS_ASSERT(mp && node && group);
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

	// Wildcards retain top-level alternatives in memo order. For opaque
	// inputs a previously visited Select also covers its index scans.
	auto appendOpaque = [&](const SNode *state) {
		const CGroupExpression *scan = nullptr;
		forEachAlternative([&](CGroupExpression *expr) {
			if (shareScans)
			{
				const auto op = expr->Pop()->Eopid();
				if (scan && expr->PgexprOrigin() == scan &&
					(op == COperator::EopLogicalIndexGet || op == COperator::EopLogicalIndexOnlyGet ||
					 op == COperator::EopLogicalBitmapTableGet))
					return;
				if (op == COperator::EopLogicalSelect) scan = expr;
			}
			if (witness && witness->Pgexpr() == expr)
			{
				witness->AddRef();
				states.push_back({state, witness});
			}
			else
				states.push_back({state, PexprRepresentative(mp, expr)});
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
				states.push_back({node, expr});
			}
		}
		else
			appendOpaque(node);
	}
	if (node->m_pnodeInput && FNodeHasAvailableRule(node->m_pnodeInput))
		appendOpaque(node->m_pnodeInput);

	if (!opaqueOnly && node->m_pdrgpedgeExact->Size())
		forEachAlternative([&](CGroupExpression *expr) {
			AppendGExprStates(mp, node, expr, states, nullptr,
				witness && witness->Pgexpr() == expr ? witness : nullptr);
		});
}

void
CDSLRulePrefixIndex::AppendAdaptedChild(CMemoryPool *mp, const SNode *node,
									   CGroup *group, const SExactEdge *edge,
									   Bindings &states) const
{
	AppendGroupStates(mp, node, group, states);
	CGroupProxy proxy(group);
	for (auto *expr = proxy.PgexprNextLogical(nullptr); expr;
		 expr = proxy.PgexprNextLogical(expr))
	{
		const auto wrapper = edge->Wrapper(expr->Pop()->Eopid(), expr->Arity());
		if (SExactEdge::EafNone == wrapper) continue;

		Bindings inner;
		if (SExactEdge::EafProjectPeelLimit == wrapper)
			AppendAdaptedChild(mp, node, (*expr)[0], edge, inner);
		else
			AppendGroupStates(mp, node, (*expr)[0], inner);

		// Keep the complete wrapper in the memo binding for the semantic matcher.
		for (auto &[state, child] : inner)
		{
			auto *children = GPOS_NEW(mp) CExpressionArray(mp, expr->Arity());
			children->Append(child.release());
			for (ULONG i = 1; i < expr->Arity(); ++i)
				children->Append(PexprRepresentative(mp, (*expr)[i]));
			expr->Pop()->AddRef();
			states.push_back({state, GPOS_NEW(mp) CExpression(
				mp, expr->Pop(), expr, children, nullptr, nullptr)});
		}
	}
}

void
CDSLRulePrefixIndex::AppendChildStates(
	CMemoryPool *mp, SBinding<CExpressionArray> &prefix, Bindings &matches,
	ChildBindings &next, CExpression *tail, BOOL reuse)
{
	if (next.empty()) next.reserve(matches.size());
	for (auto &match : matches)
	{
		// The last ordinary branch takes the prefix. A synthetic UNION suffix
		// may still be followed by wildcard matches of the original flat arm.
		CExpressionArray *children;
		if (!tail && &match == &matches.back())
			children = prefix.value.release();
		else
		{
			children = GPOS_NEW(mp) CExpressionArray(mp);
			CUtils::AddRefAppend(children, prefix.value.get());
		}

		if (tail)
		{
			// Restore the flat memo arms, stripping the synthetic column rename.
			for (ULONG arm = 0; arm < match.value->Arity(); ++arm)
			{
				CExpression *bound = (*match.value)[arm];
				if (0 == arm && !(*tail)[0]->Pgexpr() &&
					COperator::EopLogicalProject == (*tail)[0]->Pop()->Eopid())
					bound = (*bound)[0];
				bound->AddRef();
				children->Append(bound);
			}
		}
		else if (reuse)
		{
			match.value->AddRef();
			children->Append(match.value.get());
		}
		else
		{
			children->Append(match.value.release());
		}
		next.push_back({match.node, children});
	}
	if (!reuse) matches.clear();
}

void
CDSLRulePrefixIndex::AppendGExprStates(CMemoryPool *mp, const SNode *pnode,
									   CGroupExpression *pgexpr, Bindings &states,
									   CExpression *view, CExpression *witness) const
{
	GPOS_ASSERT(mp && pnode);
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
			states.push_back({state, view});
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

		// With one expression per Input, the complete root already contains
		// the only possible binding. Literal children can still vary below it.
		if (witness && pnode == m_pnodeRoot && !pedge->HasWrapper() &&
			!m_fFollowDSLSelectAlternatives)
		{
			const auto *state = pedge->m_pnodeChild;
			ULONG i = 0;
			for (; i < pedge->m_ulChildren; ++i)
			{
				if (!state->m_pnodeInput || state->m_pdrgpedgeExact->Size() ||
					state->m_pdrgpentry->Size() || (*pgexpr)[i]->UlGExprs() != 1)
					break;
				state = state->m_pnodeInput;
			}
			if (i == pedge->m_ulChildren) continue;
		}

		Bindings matches;
		// Do not form a Cartesian product of access paths for opaque
		// ports. All accesses remain available in the original memo group.
		const auto *left = pedge->m_pnodeChild;
		const auto *right = left->m_pnodeInput;
		const auto *end = right ? right->m_pnodeInput : nullptr;
		const BOOL outerOnly = end && arity == 3 && pnode == m_pnodeRoot && CUtils::FApply(op);
		const BOOL set = op->Eopid() == COperator::EopLogicalUnion ||
			op->Eopid() == COperator::EopLogicalUnionAll;
		const BOOL shareScans = end && !view && !op->FPattern() &&
			(outerOnly || (set && CLogicalSetOp::PopConvert(op)->PdrgpcrOutput()->Size())) &&
			!m_pnodeRoot->m_pnodeInput && !pnode->m_pnodeInput &&
			m_pnodeRoot->FPortTerminals() && pnode->FPortTerminals() &&
			!left->m_pdrgpentry->Size() && !left->m_pdrgpedgeExact->Size() &&
			!right->m_pdrgpentry->Size() && !right->m_pdrgpedgeExact->Size() &&
			!end->m_pnodeInput && !end->m_pdrgpedgeExact->Size() && end->FPortTerminals();
		ChildBindings children, next;
		children.push_back({pedge->m_pnodeChild, GPOS_NEW(mp) CExpressionArray(mp, arity)});

		for (ULONG ulChild = 0; ulChild < pedge->m_ulChildren && !children.empty(); ++ulChild)
		{
			for (size_t i = 0; i < children.size(); ++i)
			{
				auto &prefix = children[i];
				const SNode *state = prefix.node;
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
						AppendGExprStates(mp, state, nullptr, matches, tail);
						AppendChildStates(mp, prefix, matches, next, tail);
					}
					// A wildcard sharing this trie state retains its original arm alternatives.
					if (!FNodeHasAvailableTerminal(state) && !state->m_pnodeInput)
						continue;
				}
				if (childView && !childView->Pgexpr())
					AppendGExprStates(mp, state, nullptr, matches, childView);
				else
				{
					CGroup *group = childView ? childView->Pgexpr()->Pgroup() : (*pgexpr)[ulChild];
					if (0 == ulChild && pedge->HasWrapper())
						AppendAdaptedChild(mp, state, group, pedge, matches);
					else
						AppendGroupStates(mp, state, group, matches, inspectTail,
							witness ? (*witness)[ulChild] : nullptr,
							shareScans && (!outerOnly || 0 == ulChild));
				}
				// Equal trie states at this child have the same suffix alternatives.
				// A synthetic UNION tail must still precede each flat arm.
				while (!inspectTail && i + 1 < children.size() && children[i + 1].node == state)
				{
					AppendChildStates(mp, children[i], matches, next, nullptr, true);
					++i;
				}
				AppendChildStates(mp, children[i], matches, next);
			}
			children.swap(next);
			next.clear();
		}

		// Uninspected children are fixed for this group expression. A flat UNION
		// may consume more arms in one branch, so never reuse a matched child.
		CExpression *fixed = view ? view : witness;
		ULONG fixedFrom = fixed ? 0 : arity;
		if (states.empty()) states.reserve(children.size());
		for (auto &[state, inputs] : children)
		{
			const ULONG matched = inputs->Size();
			// The complete root is already emitted. Nested prefixes still need
			// their continuation, but identical children can share its subtree.
			if (witness)
			{
				ULONG i = 0;
				while (i < matched && (*inputs)[i] == (*witness)[i]) ++i;
				if (i == matched)
				{
					if (pnode != m_pnodeRoot)
					{
						witness->AddRef();
						states.push_back({state, witness});
					}
					continue;
				}
			}
			for (ULONG i = matched; i < arity; ++i)
			{
				if (i >= fixedFrom)
				{
					(*fixed)[i]->AddRef();
					inputs->Append((*fixed)[i]);
				}
				else
					inputs->Append(PexprRepresentative(mp, (*pgexpr)[i]));
			}
			op->AddRef();
			auto *expr = view ? GPOS_NEW(mp) CExpression(mp, op, inputs.release())
				: GPOS_NEW(mp) CExpression(mp, op, pgexpr, inputs.release(), nullptr, nullptr);
			states.push_back({state, expr});
			if (matched < fixedFrom)
			{
				fixed = expr;
				fixedFrom = matched;
			}
		}
	}
}

// Look past leading Input slots before materializing any of their alternatives.
// Only a required literal child can disqualify the entire prefix.
BOOL
CDSLRulePrefixIndex::SExactEdge::FMayBindChildren(CGroupExpression *root) const
{
	// A row Apply cannot consume an EXISTS or quantified SubPlan. Only
	// reject at the root: nested bindings may also feed a wildcard rule.
	const auto id = root->Pop()->Eopid();
	if ((COperator::EopLogicalInnerApply == m_eopid &&
		 COperator::EopLogicalInnerCorrelatedApply == id) ||
		(COperator::EopLogicalLeftOuterApply == m_eopid &&
		 COperator::EopLogicalLeftOuterCorrelatedApply == id))
	{
		auto *apply = CLogicalApply::PopConvert(root->Pop());
		if (apply->PdrgPcrInner() && COperator::EopScalarSubquery != apply->EopidOriginSubq())
			return false;
	}
	const SNode *state = m_pnodeChild;
	for (ULONG i = 0; i < m_ulChildren; ++i)
	{
		if (state->m_pdrgpentry->Size()) return true;
		const auto *edges = state->m_pdrgpedgeExact;
		if (state->m_pnodeInput)
		{
			if (edges->Size()) return true;
			state = state->m_pnodeInput;
			continue;
		}
		// Keep the first representative for detailed traces of empty routes.
		if ((!i && GPOS_FTRACE(EopttracePrintDSLRule)) || (*root)[i]->FScalar() ||
			FInspectUnionTail(m_eopid, root->Arity(), i, state))
			return true;
		CGroupProxy group((*root)[i]);
		for (auto *alt = group.PgexprNextLogical(nullptr); alt; alt = group.PgexprNextLogical(alt))
			for (ULONG j = 0; j < edges->Size(); ++j)
				if (FEdgeMatchesOperator((*edges)[j], alt->Pop(), true /* allow subqueries */))
					return true;
		return false;
	}
	return true;
}

CExpressionArray *
CDSLRulePrefixIndex::PdrgpexprBindings(CMemoryPool *mp,
									   CGroupExpression *pgexprRoot) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pgexprRoot);

	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	// Root-terminal entries are routed/fallback rules without a safe physical
	// prefix. Do not build their conservative witness after all such rules have
	// exhausted their configured alternative budget.
	const auto op = pgexprRoot->Pop()->Eopid();
	// Detailed traces retain the rejected bindings and their input trees.
	if (COperator::EopLogicalCTEAnchor == op && !m_ulFallbackRules &&
		!GPOS_FTRACE(EopttracePrintDSLRule) && pgexprRoot->Pgroup() &&
		pgexprRoot->Pgroup()->Pdp() && pgexprRoot->Pgroup()->Pdp()->IsComplete())
	{
		CExpressionHandle handle(mp);
		handle.Attach(pgexprRoot);
		if (!CDSLMatcher::FCanInlineCTEAnchor(handle))
			return pdrgpexpr;
	}
	// FMatchOn binds the intersection of these two sets as the correlation slot.
	if (m_requiresUncorrelatedApply && pgexprRoot->Arity() == 3 &&
		CUtils::FApply(pgexprRoot->Pop()))
	{
		auto *left = (*pgexprRoot)[0]->Pdp();
		auto *right = (*pgexprRoot)[1]->Pdp();
		if (left && right && left->IsComplete() && right->IsComplete() &&
			!CDrvdPropRelational::GetRelationalProperties(left)->GetOutputColumns()->IsDisjoint(
				CDrvdPropRelational::GetRelationalProperties(right)->GetOuterReferences()))
			return pdrgpexpr;
	}
	// A whole bucket can be impossible before constructing any input trees.
	if (m_distinctOnly && (COperator::EopLogicalGbAgg == op ||
						   COperator::EopLogicalGbAggDeduplicate == op) &&
		!CLogicalGbAgg::PopConvert(pgexprRoot->Pop())->FGlobal())
		return pdrgpexpr;
	// Detailed traces number every binding, including routes with no candidates.
	const BOOL checkOn = pgexprRoot->Arity() == 3 &&
		(m_allRequireEmptyOn[0] || m_allRequireEmptyOn[1]) && !GPOS_FTRACE(EopttracePrintDSLRule);
	if (pgexprRoot->Arity() && (checkOn || m_requiresSubquery ||
		(m_distinctOnly && COperator::EopLogicalGbAgg == op)))
	{
		auto *last = (*pgexprRoot)[pgexprRoot->Arity() - 1];
		auto *scalar = last->FScalar() ? last->PexprScalarRep() : nullptr;
		if (scalar && last->FScalarRepIsExact())
		{
			// A shared AttrsEmpty requirement can reject the whole bucket before
			// constructing either input. Mixed buckets still check each rule.
			if (checkOn && last->Pdp() && last->Pdp()->IsComplete())
			{
				const auto *used = CDrvdPropScalar::GetDrvdScalarProps(last->Pdp())->GetUsedColumns();
				for (ULONG side = 0; side < 2; ++side)
				{
					if (!m_allRequireEmptyOn[side]) continue;
					auto *props = (*pgexprRoot)[side]->Pdp();
					if (props && props->IsComplete() &&
						!used->IsDisjoint(
							CDrvdPropRelational::GetRelationalProperties(props)->GetOutputColumns()))
						return pdrgpexpr;
				}
			}
			if (m_requiresSubquery && !scalar->DeriveHasSubquery())
				return pdrgpexpr;
			// Proj* can also represent the input of a DISTINCT aggregate.
			if (m_distinctOnly && COperator::EopLogicalGbAgg == op &&
				COperator::EopScalarProjectList == scalar->Pop()->Eopid() &&
				scalar->Arity() && !scalar->DeriveTotalDistinctAggs())
				return pdrgpexpr;
		}
	}
	if (!m_ulFallbackRules && !m_pnodeRoot->m_pnodeInput &&
		1 == m_pnodeRoot->m_pdrgpedgeExact->Size())
	{
		const auto *edge = (*m_pnodeRoot->m_pdrgpedgeExact)[0];
		if (edge->m_ulChildren && pgexprRoot->Arity() >= edge->m_ulChildren &&
			!edge->HasWrapper() && !edge->FMayBindChildren(pgexprRoot))
			return pdrgpexpr;
	}
	const BOOL emptyDistinct = (COperator::EopLogicalUnion == op ||
		COperator::EopLogicalIntersect == op || COperator::EopLogicalDifference == op) &&
		0 == CLogicalSetOp::PopConvert(pgexprRoot->Pop())->PdrgpcrOutput()->Size();
	BOOL firstComplete = false;
	if (0 == m_pnodeRoot->m_pdrgpentry->Size() ||
		FNodeHasAvailableTerminal(m_pnodeRoot))
	{
		firstComplete = true;
		CExpression *pexprRepresentative =
			PexprRepresentative(mp, pgexprRoot, 0, &firstComplete);
		pdrgpexpr->Append(pexprRepresentative);
		// A complete representative is the sole binding for a fallback-only root.
		if (firstComplete && !m_pnodeRoot->m_pdrgpedgeExact->Size())
			return pdrgpexpr;
	}

	Bindings states;
	// Only a complete representative can be reused at a shallower depth:
	// a depth-limited leaf could hide a subtree required by a binding.
	AppendGExprStates(mp, m_pnodeRoot, pgexprRoot, states, nullptr,
		firstComplete ? (*pdrgpexpr)[0] : nullptr);
	// One candidate needs at most one comparison with the representative.
	// Avoid hashing both trees. Empty-row sets may supply a further binding.
	if (!emptyDistinct && states.size() <= 1)
	{
		if (!states.empty() && FNodeHasAvailableTerminal(states.front().node) &&
			(!pdrgpexpr->Size() || !(*pdrgpexpr)[0]->Matches(states.front().value.get())))
			pdrgpexpr->Append(states.front().value.release());
		return pdrgpexpr;
	}
	BindingSet seen(0, CExpression::HashValue, FEqualBindings);
	if (pdrgpexpr->Size()) seen.insert((*pdrgpexpr)[0]);
	for (auto &[state, expr] : states)
	{
		// A partial prefix without a terminal must not invoke the shell.
		if (FNodeHasAvailableTerminal(state) && seen.insert(expr.get()).second)
			pdrgpexpr->Append(expr.release());
	}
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
