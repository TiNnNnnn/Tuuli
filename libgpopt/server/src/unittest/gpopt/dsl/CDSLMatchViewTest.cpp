//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLMatchViewTest.h"

#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/COrderSpec.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/dsl/CDSLRulePrefixIndex.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalFullOuterJoin.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

GPOS_RESULT
CDSLMatchViewTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(CDSLMatchViewTest::EresUnittest_RepeatedInput),
		GPOS_UNITTEST_FUNC(
			CDSLMatchViewTest::EresUnittest_AggregateAndOrderViews),
		GPOS_UNITTEST_FUNC(
			CDSLMatchViewTest::EresUnittest_JoinSpineAndCarrierViews),
		GPOS_UNITTEST_FUNC(
			CDSLMatchViewTest::EresUnittest_FilterJoinKindIsExact),
		GPOS_UNITTEST_FUNC(
			CDSLMatchViewTest::EresUnittest_CorrelatedInnerJoinFilterView),
	};
	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLMatchViewTest::EresUnittest_CorrelatedInnerJoinFilterView()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("match_view_corr_left", 1, &pdrgpcrLeft);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("match_view_corr_right", 1, &pdrgpcrRight);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("match_view_corr_outer", 1, &pdrgpcrOuter);

	CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]));
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrOuter)[0]));
	CExpression *pexprPred =
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);
	pexprLeft->Release();
	pexprRight->Release();
	pexprPred->Release();

	CWStringDynamic error(mp);
	CAutoRef<CDSLRule> filter(CDSLRuleParser::PdslruleParse(mp,
		"Filter<p0 a0 a1>(Input<t0>)|Input<t1>|t1 := t0", nullptr, &error));
	CAutoRef<CDSLRule> pushed(CDSLRuleParser::PdslruleParse(mp,
		"Filter<p0 a0>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|Input<t2>|t2 := t0", nullptr, &error));
	GPOS_UNITTEST_ASSERT(filter.Value() && pushed.Value());
	CDSLRulePrefixIndex index(mp);
	index.Insert(filter.Value(), 0, COperator::EopLogicalInnerJoin);
	index.Insert(pushed.Value(), 1, COperator::EopLogicalInnerJoin);
	auto check = [&](CExpression *join, BOOL local) {
		CAutoRef<CDSLRuleArray> rules(index.PdrgpruleCandidates(mp, join));
		return rules->Size() == (local ? 1UL : 2UL) &&
			(*rules.Value())[0] == (local ? pushed.Value() : filter.Value());
	};
	CAutoRef<CExpression> local(fix.PexprLogicalInnerJoin(
		(*pexprJoin)[0], (*pexprJoin)[1], (*(*pexprJoin)[2])[0]));
	GPOS_UNITTEST_ASSERT(check(local.Value(), true) && check(pexprJoin, false));
	// A keyed join can reverse the inputs, while an ON capture keeps their order.
	CAutoRef<CDSLRule> keyed(CDSLRuleParser::PdslruleParse(mp,
		"InnerJoin<a0 a1>(Input<t0>,Filter<p0 a2>(Input<t1>))|Input<t2>|t2 := t0", nullptr, &error));
	CAutoRef<CDSLRule> ordered(CDSLRuleParser::PdslruleParse(mp,
		"InnerJoin<p1 a0 a1>(Input<t0>,Filter<p0 a2>(Input<t1>))|Input<t2>|t2 := t0", nullptr, &error));
	GPOS_UNITTEST_ASSERT(keyed.Value() && ordered.Value());
	CDSLRulePrefixIndex joins(mp);
	joins.Insert(keyed.Value(), 0, COperator::EopLogicalInnerJoin);
	joins.Insert(ordered.Value(), 1, COperator::EopLogicalInnerJoin);
	CAutoRef<CExpression> select(fix.PexprLogicalSelect((*pexprJoin)[0], (*pexprJoin)[2]));
	CAutoRef<CExpression> reversed(fix.PexprLogicalInnerJoin(select.Value(), (*pexprJoin)[1], (*pexprJoin)[2]));
	CAutoRef<CDSLRuleArray> candidates(joins.PdrgpruleCandidates(mp, reversed.Value()));
	GPOS_UNITTEST_ASSERT(candidates->Size() == 1 && (*candidates.Value())[0] == keyed.Value());


	CExpression *pexprView =
		CDSLMatchView::PexprCorrelatedInnerJoinFilter(mp, pexprJoin);
	GPOS_UNITTEST_ASSERT(nullptr != pexprView);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == pexprView->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				(*pexprView)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*(*pexprView)[0])[2]));
	GPOS_UNITTEST_ASSERT((*pexprView)[1]->Matches((*pexprJoin)[2]));

	pexprView->Release();
	pexprView = CDSLMatchView::PexprCorrelatedInnerJoinFilter(mp, pexprJoin, true);
	GPOS_UNITTEST_ASSERT(nullptr != pexprView && (*pexprView)[1] == (*pexprJoin)[2]);
	pexprView->Release();

	for (BOOL unsafe : {false, true})
	{
		CExpression *query = fix.PexprLogicalGet("match_view_exists", 1, nullptr);
		if (unsafe)
			query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), query);
		CExpressionArray *conjuncts = GPOS_NEW(mp) CExpressionArray(mp);
		conjuncts->Append(fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]));
		conjuncts->Append(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubqueryExists(mp), query));
		CExpression *predicate = CPredicateUtils::PexprConjunction(mp, conjuncts);
		CExpression *join = fix.PexprLogicalInnerJoin(
			(*pexprJoin)[0], (*pexprJoin)[1], predicate);
		predicate->Release();
		GPOS_UNITTEST_ASSERT(check(join, false));
		CExpression *view = CDSLMatchView::PexprCorrelatedInnerJoinFilter(mp, join, true);
		GPOS_UNITTEST_ASSERT((nullptr == view) == unsafe);
		if (nullptr != view)
		{
			GPOS_UNITTEST_ASSERT((*view)[1] == (*join)[2]);
			GPOS_UNITTEST_ASSERT((*(*view)[0])[0] == (*join)[0]);
			GPOS_UNITTEST_ASSERT((*(*view)[0])[1] == (*join)[1]);
			GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*(*view)[0])[2]));
			view->Release();
			// Legacy extraction retains the local comparison inside the Join.
			view = CDSLMatchView::PexprCorrelatedInnerJoinFilter(mp, join);
			GPOS_UNITTEST_ASSERT(nullptr != view && (*view)[1] == (*(*join)[2])[1]);
			view->Release();
		}
		join->Release();
	}
	pexprJoin->Release();
	pexprOuter->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLMatchViewTest::EresUnittest_AggregateAndOrderViews()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcr = nullptr;
	CExpression *pexprGet =
		fix.PexprLogicalGet("match_view_agg", 2, &pdrgpcr);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcr)[0]);
	CExpression *pexprAgg =
		fix.PexprLogicalGbAgg(pexprGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();
	CExpression *pexprHaving =
		fix.PexprEqPred((*pdrgpcr)[0], (*pdrgpcr)[0]);
	CExpression *pexprSelect =
		fix.PexprLogicalSelect(pexprAgg, pexprHaving);
	pexprHaving->Release();

	CDSLMatchView::SAggregate aggView;
	GPOS_UNITTEST_ASSERT(CDSLMatchView::FAggregate(pexprSelect, true, &aggView));
	GPOS_UNITTEST_ASSERT(aggView.m_pexprAgg == pexprAgg);
	GPOS_UNITTEST_ASSERT(nullptr != aggView.m_pexprHaving);
	GPOS_UNITTEST_ASSERT(!CDSLMatchView::FAggregate(pexprSelect, false, &aggView));
	CWStringDynamic error(mp);
	CAutoRef<CDSLRule> agg(CDSLRuleParser::PdslruleParse(mp,
		"Agg<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|t1 := t0", nullptr, &error));
	GPOS_UNITTEST_ASSERT(agg.Value());
	for (auto *expr : {pexprAgg, pexprSelect})
	{
		CDSLRulePrefixIndex index(mp);
		index.Insert(agg.Value(), 0, expr->Pop()->Eopid());
		CAutoRef<CDSLRuleArray> candidates(index.PdrgpruleCandidates(mp, expr));
		GPOS_UNITTEST_ASSERT(candidates->Size() == 0);
	}
	CExpression *pexprTrue = CUtils::PexprScalarConstBool(mp, true);
	CExpression *pexprIdentity =
		fix.PexprLogicalSelect(pexprAgg, pexprTrue);
	pexprTrue->Release();
	CExpression *pexprDedup = nullptr;
	CColRefArray *pdrgpcrIdentity = nullptr;
	GPOS_UNITTEST_ASSERT(CDSLMatchView::FDedupIdentity(
		pexprIdentity, &pexprDedup, &pdrgpcrIdentity));
	GPOS_UNITTEST_ASSERT(pexprDedup == pexprAgg);
	GPOS_UNITTEST_ASSERT(1 == pdrgpcrIdentity->Size());

	COrderSpec *pos = GPOS_NEW(mp) COrderSpec(mp);
	pexprGet->AddRef();
	CExpression *pexprLimit = GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CLogicalLimit(
			mp, pos, true /*global*/, true /*has count*/, false /*top DML*/),
		pexprGet, CUtils::PexprScalarConstInt8(mp, 0),
		CUtils::PexprScalarConstInt8(mp, 5));
	CDSLMatchView::SOrderLimit limitView;
	GPOS_UNITTEST_ASSERT(CDSLMatchView::FOrderLimit(pexprLimit, &limitView));
	GPOS_UNITTEST_ASSERT(limitView.m_pexprChild == pexprGet);
	GPOS_UNITTEST_ASSERT(limitView.m_fHasLimit);

	CExpression *pexprFirstShell = nullptr;
	GPOS_UNITTEST_ASSERT(pexprGet == CDSLMatchView::PexprPeelOrderLimit(
		pexprLimit, &pexprFirstShell));
	GPOS_UNITTEST_ASSERT(pexprFirstShell == pexprLimit);

	pexprLimit->Release();
	pexprIdentity->Release();
	pexprSelect->Release();
	pexprAgg->Release();
	pexprGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLMatchViewTest::EresUnittest_JoinSpineAndCarrierViews()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("match_view_left", 1, &pdrgpcrLeft);
	CExpression *pexprFilter =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrLeft)[0]);
	CExpression *pexprSelect =
		fix.PexprLogicalSelect(pexprLeft, pexprFilter);
	pexprFilter->Release();
	pexprLeft->Release();

	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("match_view_right", 1, &pdrgpcrRight);
	CExpression *pexprJoinPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin = fix.PexprLogicalInnerJoin(
		pexprSelect, pexprRight, pexprJoinPred);

	const auto id = COperator::EopLogicalSelect;
	const auto accept = [](CExpression *) { return true; };
	const auto check = [&](CExpression *carrier, CExpression *input) {
		CAutoRef<CExpression> rebased(
			CDSLMatchView::PexprRebaseInSubCarrier(mp, carrier, input));
		return carrier == pexprSelect && input->Pop() == pexprJoin->Pop() &&
			(*input)[0] == (*carrier)[0] && (*input)[1] == (*pexprJoin)[1] &&
			(*input)[2] == (*pexprJoin)[2] && rebased.Value() &&
			(*rebased)[0] == input && (*rebased)[1] == (*carrier)[1] &&
			!CDSLMatchView::FPlainEqAny((*rebased)[1]);
	};
	BOOL valid = CDSLMatchView::FVisitJoinSpine(mp, pexprJoin, id, accept, check) &&
		!CDSLMatchView::FDirectExists(nullptr);

	CAutoRef<CExpression> right_pred(fix.PexprEqConst((*pdrgpcrRight)[0], 1));
	CAutoRef<CExpression> right(fix.PexprLogicalSelect(pexprRight, right_pred.Value()));
	CAutoRef<CExpression> both(fix.PexprLogicalInnerJoin(
		pexprSelect, right.Value(), pexprJoinPred));
	CAutoRef<CExpression> outer(fix.PexprLogicalLeftOuterJoin(
		pexprSelect, right.Value(), pexprJoinPred));
	CAutoRef<CExpression> nested(fix.PexprLogicalSelect(pexprJoin, (*pexprSelect)[1]));

	// Verify the visited prefix, including a rejected parent and the nullable side.
	const auto visits = [&](CExpression *root, CExpression *first,
		CExpression *second, ULONG stop) {
		ULONG count = 0;
		BOOL ordered = true;
		const BOOL matched = CDSLMatchView::FVisitJoinSpine(mp, root, id, accept,
			[&](CExpression *carrier, CExpression *) {
				ordered = ordered && carrier == (0 == count ? first : second);
				return ++count == stop;
			});
		return ordered && matched == (0 < stop) && count == (second ? 2u : 1u);
	};
	// Skip a carrier before constructing its view, without pruning its descendants.
	const BOOL skipped = CDSLMatchView::FVisitJoinSpine(mp, nested.Value(), id,
		[&](CExpression *carrier) { return carrier != nested.Value(); },
		[&](CExpression *carrier, CExpression *input) {
			return carrier == pexprSelect && input->Pop() == nested->Pop() &&
				check(carrier, (*input)[0]);
		});
	valid = valid && skipped && visits(both.Value(), pexprSelect, right.Value(), 2) &&
		visits(both.Value(), pexprSelect, nullptr, 1) &&
		visits(outer.Value(), pexprSelect, nullptr, 0) &&
		visits(nested.Value(), nested.Value(), pexprSelect, 2);

	// Orient the key vectors without rewriting the comparison or dropping same-side equalities.
	CAutoRef<CExpression> reversed(fix.PexprEqPred((*pdrgpcrRight)[0], (*pdrgpcrLeft)[0]));
	CAutoRef<CExpression> mixed(
		CPredicateUtils::PexprConjunction(mp, reversed.Value(), (*pexprSelect)[1]));
	CAutoRef<CColRefArray> lhs(GPOS_NEW(mp) CColRefArray(mp)), rhs(GPOS_NEW(mp) CColRefArray(mp));
	CAutoRef<CExpressionArray> keys(GPOS_NEW(mp) CExpressionArray(mp));
	CAutoRef<CExpressionArray> rest(GPOS_NEW(mp) CExpressionArray(mp));
	valid = valid && CDSLMatchView::FSplitJoinPredicate(mixed.Value(), pexprSelect,
		lhs.Value(), rhs.Value(), rest.Value(), keys.Value()) &&
		1 == lhs->Size() && (*lhs)[0] == (*pdrgpcrLeft)[0] &&
		1 == rhs->Size() && (*rhs)[0] == (*pdrgpcrRight)[0] &&
		1 == keys->Size() && (*keys)[0] == reversed.Value() &&
		1 == rest->Size() && (*rest)[0] == (*pexprSelect)[1];
	lhs->Clear();
	rhs->Clear();
	valid = valid && !CDSLMatchView::FSplitJoinPredicate(mixed.Value(), pexprSelect,
		lhs.Value(), rhs.Value(), nullptr);
	pexprSelect->Release();
	pexprRight->Release();
	pexprJoinPred->Release();
	pexprJoin->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLMatchViewTest::EresUnittest_FilterJoinKindIsExact()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CWStringDynamic error(mp);
	CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp,
		"Filter<p0 a0>(InnerJoin<a1 a2>(Input<t0>,Input<t1>))|Input<t2>|t2 := t0",
		nullptr, &error));
	GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
	CColRefArray *leftColumns = nullptr;
	CColRefArray *rightColumns = nullptr;
	CExpression *left = fix.PexprLogicalGet("exact_filter_left", 1, &leftColumns);
	CExpression *right = fix.PexprLogicalGet("exact_filter_right", 1, &rightColumns);
	CExpression *on = fix.PexprEqPred((*leftColumns)[0], (*rightColumns)[0]);
	CExpressionArray *conjuncts = GPOS_NEW(mp) CExpressionArray(mp);
	conjuncts->Append(CUtils::PexprNegate(mp, fix.PexprPredAtom((*leftColumns)[0])));
	conjuncts->Append(CUtils::PexprNegate(mp, fix.PexprPredAtom((*rightColumns)[0])));
	CExpression *predicate = CPredicateUtils::PexprConjunction(mp, conjuncts);
	GPOS_UNITTEST_ASSERT(CPredicateUtils::FNullRejecting(mp, predicate, left->DeriveOutputColumns()));
	GPOS_UNITTEST_ASSERT(CPredicateUtils::FNullRejecting(mp, predicate, right->DeriveOutputColumns()));
	BOOL valid = true;
	for (ULONG kind = 0; kind < 3; ++kind)
	{
		CExpression *join = nullptr;
		if (0 == kind)
			join = fix.PexprLogicalInnerJoin(left, right, on);
		else if (1 == kind)
			join = fix.PexprLogicalLeftOuterJoin(left, right, on);
		else
		{
			left->AddRef();
			right->AddRef();
			on->AddRef();
			join = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalFullOuterJoin(mp), left, right, on);
		}
		CExpression *source = fix.PexprLogicalSelect(join, predicate);
		// Even a predicate rejecting both NULL sides cannot change the matched kind.
		for (BOOL typed : {false, true})
		{
			CDSLMatcher matcher(mp, typed ? rule.Value() : nullptr);
			CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
			valid = (matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model.Value()) ==
				(0 == kind)) && valid;
		}
		source->Release();
		join->Release();
	}
	predicate->Release();
	on->Release();
	left->Release();
	right->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

// Repeated source identifiers compare exact captured trees, not allocation addresses.
// This is a matching probe, not a registered identity rewrite.
GPOS_RESULT
CDSLMatchViewTest::EresUnittest_RepeatedInput()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CWStringDynamic error(mp);
	CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp,
		"Input<t0>|Input<t1>|t1 := t0", nullptr, &error));
	GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
	const auto *pattern = rule->PfragSrc()->PopRoot();
	const auto *table = (*pattern->Pdrgpsym())[0];
	CColRefArray *columns = nullptr;
	CAutoRef<CExpression> input(fix.PexprLogicalGet("repeated_input", 2, &columns));
	CAutoRef<CExpression> predicate(fix.PexprEqPred((*columns)[0], (*columns)[0]));
	CAutoRef<CExpression> source(fix.PexprLogicalSelect(input.Value(), predicate.Value()));
	CAutoRef<UlongToColRefMap> mapping(GPOS_NEW(mp) UlongToColRefMap(mp));
	CAutoRef<CExpression> copy(source->PexprCopyWithRemappedColumns(mp, mapping.Value(), false));
	GPOS_UNITTEST_ASSERT(source.Value() != copy.Value() &&
		(*source)[0] != (*copy)[0] && (*source)[1] != (*copy)[1]);
	CDSLMatcher matcher(mp, rule.Value());
	CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
	GPOS_UNITTEST_ASSERT(matcher.FMatch(pattern, source.Value(), model.Value()));
	GPOS_UNITTEST_ASSERT(matcher.FMatch(pattern, copy.Value(), model.Value()));
	GPOS_UNITTEST_ASSERT(model->PexprTable(table) == source.Value());

	// The same base relation is insufficient: predicates, columns and tree
	// structure remain part of the capture. A rejected rebind preserves it.
	CAutoRef<CExpression> otherPredicate(fix.PexprEqPred((*columns)[0], (*columns)[1]));
	CAutoRef<CExpression> changed(fix.PexprLogicalSelect(input.Value(), otherPredicate.Value()));
	CAutoRef<CExpression> renamed(fix.PexprLogicalGet("repeated_input", 2));
	for (CExpression *invalid : {changed.Value(), input.Value(), renamed.Value(), predicate.Value()})
	{
		GPOS_UNITTEST_ASSERT(!matcher.FMatch(pattern, invalid, model.Value()));
		GPOS_UNITTEST_ASSERT(model->PexprTable(table) == source.Value());
	}
	return GPOS_OK;
}

// EOF
