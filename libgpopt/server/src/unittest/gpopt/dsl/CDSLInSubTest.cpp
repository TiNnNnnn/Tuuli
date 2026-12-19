//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	Uses MONSOON/dataset/rules/fewshot_curated.txt:4 verbatim.
//--------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLInSubTest.h"

#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/common/CAutoRef.h"
#include <string>
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/dsl/CDSLRulePrefixIndex.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalLeftSemiApply.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarCoalesce.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubqueryNotExists.h"
#include "gpopt/xforms/CSubqueryHandler.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

#define GPOPT_DSL_CORPUS_INSUB_ELIM_RULE                                  \
	"InSubFilter<a1>(Input<t0>,Proj<a0 s0>(Input<t1>))|Input<t2>|"      \
	"TableEq(t0,t1);AttrsEq(a0,a1);AttrsSub(a0,t1);AttrsSub(a1,t0);"    \
	"NotNull(t1,a0);NotNull(t0,a1);TableEq(t2,t0)"

#define GPOPT_DSL_INSUB_IDENTITY_RULE                                     \
	"InSubFilter<a0>(Input<t0>,Input<t1>)|"                              \
	"InSubFilter<a1>(Input<t2>,Input<t3>)|"                              \
	"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a1,a0)"

#define GPOPT_DSL_INSUB_DISTINCT_DROP_RULE                                \
	"InSubFilter<a0>(Input<t0>,Proj*<a1 s0>(Input<t1>))|"                \
	"InSubFilter<a2>(Input<t2>,Proj<a3 s1>(Input<t3>))|"                 \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);t2 := t0;t3 := t1;"               \
	"a2 := a0;a3 := a1;s1 := s0"

#define GPOPT_DSL_REPEATED_IN_ELIM_RULE                                  \
	"InSubFilter<a1>(InSubFilter<a0>(Input<t0>,Input<t1>),Input<t2>)|"  \
	"InSubFilter<a2>(Input<t3>,Input<t4>)|"                             \
	"TableEq(t1,t2);AttrsEq(a0,a1);AttrsSub(a0,t0);AttrsSub(a1,t0);"   \
	"TableEq(t3,t0);TableEq(t4,t1);AttrsEq(a2,a0)"

#define GPOPT_DSL_INSUB_JOIN_REMAP_RULE                                  \
	"InSubFilter<a2>(InnerJoin<a0 a1>(Input<t0>,Input<t1>),Input<t2>)|" \
	"InSubFilter<a5>(InnerJoin<a3 a4>(Input<t3>,Input<t4>),Input<t5>)|" \
	"AttrsEq(a0,a2);AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a2,t0);"   \
	"TableEq(t3,t0);TableEq(t4,t1);TableEq(t5,t2);"                    \
	"AttrsEq(a3,a0);AttrsEq(a4,a1);AttrsEq(a5,a1)"

#define GPOPT_DSL_FILTER_CARRIER_REMAP_RULE                               \
	"Filter<p0 a2>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|"             \
	"Filter<p1 a5>(InnerJoin<a3 a4>(Input<t2>,Input<t3>))|"             \
	"AttrsEq(a1,a2);AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a2,t1);"   \
	"AttrsSub(a5,t0);TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a3,a0);"     \
	"AttrsEq(a4,a1);AttrsEq(a5,a0);PredicateEq(p1,p0)"

#define GPOPT_DSL_SEMIJOIN_TO_INNERJOIN_RULE                              \
	"Proj<a2 s1>(InSubFilter<a1>(Input<t0>,Proj<a0 s0>(Input<t1>)))|"   \
	"Proj<a6 s3>(InnerJoin<a3 a4>(Input<t2>,Proj*<a5 s2>(Input<t3>)))|" \
	"AttrsSub(a0,t1);AttrsSub(a1,t0);AttrsSub(a2,t0);"                   \
	"TableEq(t2,t0);TableEq(t3,t1);"                                   \
	"AttrsEq(a3,a1);AttrsEq(a4,a0);AttrsEq(a5,a0);SchemaEq(s2,s0);"     \
	"AttrsEq(a6,a2);SchemaEq(s3,s1)"

#define GPOPT_DSL_RESIDUAL_INSUB_MATCH_RULE                              \
	"InSubFilter<a0 a1 p0 a2 a3>(Input<t0>,Input<t1>)|Input<t2>|"      \
	"TableEq(t2,t0)"

#define GPOPT_DSL_TYPED_SEMIJOIN_TO_INNERJOIN_RULE                       \
	"Proj<a2 s1>(InSubFilter<a1>(Input<t0>,Proj<a0 s0>(Input<t1>)))|"   \
	"Proj<a6 s3>(InnerJoin<a3 a4>(Input<t2>,Proj*<a5 s2>(Input<t3>)))|" \
	"AttrsSub(a0,t1);AttrsSub(a1,t0);AttrsSub(a2,t0);t2 := t0;t3 := t1;" \
	"a3 := a1;a4 := a0;a5 := a0;s2 := s0;a6 := a2;s3 := s1"

#define GPOPT_DSL_RESIDUAL_INSUB_TARGET_RULE                             \
	"InnerJoin<a0 a1 p0 a2 a3>(Input<t0>,Input<t1>)|"                  \
	"InSubFilter<a4 a5 p1 a6 a7>(Input<t2>,Input<t3>)|"                \
	"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a4,a0);AttrsEq(a5,a1);"     \
	"PredicateEq(p1,p0);AttrsEq(a6,a2);AttrsEq(a7,a3)"

namespace
{
CExpression *
PexprScalarAny(CMemoryPool *mp, CDSLTestFixture &fix,
			   CExpression *pexprInner, CColRef *pcrOuter, CColRef *pcrInner)
{
	CExpression *pexprEq = fix.PexprEqPred(pcrOuter, pcrInner);
	CScalarCmp *popEq = CScalarCmp::PopConvert(pexprEq->Pop());
	IMDId *pmdidEq = popEq->MdIdOp();
	pmdidEq->AddRef();
	CWStringConst *pstrEq =
		GPOS_NEW(mp) CWStringConst(mp, popEq->Pstr()->GetBuffer());
	pexprEq->Release();

	CExpression *pexprOuterScalar = CUtils::PexprScalarIdent(mp, pcrOuter);
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryAny(mp, pmdidEq, pstrEq, pcrInner),
		pexprInner, pexprOuterScalar);
}

CDSLRule *
PruleParse(CMemoryPool *mp, const CHAR *szRule)
{
	CWStringDynamic strErr(mp);
	return CDSLRuleParser::PdslruleParse(mp, szRule, "EQ", &strErr);
}
}  // namespace

static GPOS_RESULT
EresTypedJoinSpineMembership()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CAutoRef<CDSLRule> rule(PruleParse(mp, GPOPT_DSL_TYPED_SEMIJOIN_TO_INNERJOIN_RULE));
	GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
	CDSLRulePrefixIndex index(mp);
	index.Insert(rule.Value(), 0, COperator::EopLogicalProject);
	for (ULONG carrier = 0; carrier < 3; ++carrier)
	for (BOOL swapped : {false, true})
	// Direct, preserved-side LOJ, nullable-side LOJ, fallible/demand-sensitive
	// sibling, and SRF sibling. Routing must audit the crossed tree, not just IN.
	for (ULONG shape = 0; shape < 5; ++shape)
	{
		CColRefArray *left_cols = nullptr, *inner_cols = nullptr, *sibling_cols = nullptr;
		CAutoRef<CExpression> left(fix.PexprLogicalGet("route_left", 1, &left_cols));
		CAutoRef<CExpression> inner(fix.PexprLogicalGet("route_inner", 1, &inner_cols));
		CAutoRef<CExpression> sibling(fix.PexprLogicalGet("route_sibling", 1, &sibling_cols));
		CAutoRef<CExpression> comparison(fix.PexprEqPred((*left_cols)[0], (*inner_cols)[0]));
		CAutoRef<CExpression> routed;
		if (carrier == 0)
		{
			inner->AddRef();
			CAutoRef<CExpression> any(PexprScalarAny(mp, fix, inner.Value(), (*left_cols)[0], (*inner_cols)[0]));
			routed = fix.PexprLogicalSelect(left.Value(), any.Value());
		}
		else
		{
			left->AddRef();
			inner->AddRef();
			comparison->AddRef();
			routed = carrier == 1
				? CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(mp, left.Value(), inner.Value(),
					(*inner_cols)[0], COperator::EopScalarSubqueryAny, comparison.Value())
				: GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp),
					left.Value(), inner.Value(), comparison.Value());
		}
		if (shape == 1 || shape == 2)
		{
			CAutoRef<CExpression> extra(fix.PexprLogicalGet("route_nullable", 1));
			CAutoRef<CExpression> on(CUtils::PexprScalarConstBool(mp, true));
			CExpression *nested = shape == 1
				? fix.PexprLogicalLeftOuterJoin(routed.Value(), extra.Value(), on.Value())
				: fix.PexprLogicalLeftOuterJoin(extra.Value(), routed.Value(), on.Value());
			routed->Release();
			routed = nested;
		}
		if (shape == 3 || shape == 4)
			sibling = shape == 3 ? CUtils::PexprLimit(mp, sibling.Value(), 0, 1)
				: CUtils::PexprAddProjection(mp, sibling.Value(), fix.PexprGenerateSeries((*sibling_cols)[0]));
		CAutoRef<CExpression> on(fix.PexprEqPred((*left_cols)[0], (*sibling_cols)[0]));
		CAutoRef<CExpression> join(fix.PexprLogicalInnerJoin(
			swapped ? sibling.Value() : routed.Value(), swapped ? routed.Value() : sibling.Value(), on.Value()));
		CAutoRef<CExpression> source(CDSLMatchView::PexprColumnProject(mp, join.Value(), left_cols));
		CAutoRef<CDSLRuleArray> candidates(index.PdrgpruleCandidates(mp, source.Value()));
		GPOS_UNITTEST_ASSERT(1 == candidates->Size());
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		const BOOL matched = CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(), source.Value(), model.Value());
		if (matched != (shape < 2))
			GPOS_TRACE_FORMAT("typed route carrier=%lu swapped=%u shape=%lu matched=%u", carrier, swapped, shape, matched);
		GPOS_UNITTEST_ASSERT(matched == (shape < 2));
		if (!matched) continue;
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
		CAutoRef<CExpression> target(CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(nullptr != target.Value());
		CExpression *result = COperator::EopLogicalProject == target->Pop()->Eopid() ? (*target)[0] : target.Value();
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == result->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CUtils::Equals((*result)[2], comparison.Value()));
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == (*result)[0]->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CUtils::Equals((*(*result)[0])[2], on.Value()));
		GPOS_UNITTEST_ASSERT(target->DeriveOutputColumns()->ContainsAll(source->DeriveOutputColumns()));
		GPOS_UNITTEST_ASSERT(0 == target->DeriveOuterReferences()->Size());
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresTypedApplyMembership()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CAutoRef<CDSLRule> rule(PruleParse(mp, GPOPT_DSL_TYPED_SEMIJOIN_TO_INNERJOIN_RULE));
	GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
	CDSLRulePrefixIndex index(mp);
	index.Insert(rule.Value(), 0, COperator::EopLogicalProject);
	for (BOOL swapped : {false, true})
	for (BOOL pushed : {false, true})
	// Valid, external key, wrong selected column, LIMIT, SRF, non-equality,
	// and a non-ANY origin must share the same conservative decoder.
	for (ULONG scope = 0; scope < 7; ++scope)
	{
		CColRefArray *left_cols = nullptr, *right_cols = nullptr;
		CAutoRef<CExpression> left(fix.PexprLogicalGet("apply_binding_left", 1, &left_cols));
		CAutoRef<CExpression> right(fix.PexprLogicalGet("apply_binding_right", 2, &right_cols));
		if (scope == 3 || scope == 4)
		{
			right = scope == 3 ? CUtils::PexprLimit(mp, right.Value(), 0, 1)
				: CUtils::PexprAddProjection(mp, right.Value(), fix.PexprGenerateSeries((*right_cols)[0]));
		}
		CColRef *outer = scope == 1 ? fix.PcrCreateInt4("outside") : (*left_cols)[0];
		CAutoRef<CExpression> comparison(CUtils::PexprScalarCmp(mp,
			CUtils::PexprScalarIdent(mp, swapped ? (*right_cols)[0] : outer),
			CUtils::PexprScalarIdent(mp, swapped ? outer : (*right_cols)[0]),
			scope == 5 ? IMDType::EcmptNEq : IMDType::EcmptEq));
		CAutoRef<CExpression> residual(fix.PexprEqPred((*right_cols)[1], (*right_cols)[1]));
		CAutoRef<CExpression> predicate(pushed
			? CPredicateUtils::PexprConjunction(mp, comparison.Value(), residual.Value())
			: nullptr);
		CExpression *inner = pushed ? fix.PexprLogicalSelect(right.Value(), predicate.Value()) : right.Value();
		if (!pushed) inner->AddRef();
		left->AddRef();
		CExpression *on = pushed ? CUtils::PexprScalarConstBool(mp, true) : comparison.Value();
		if (!pushed) on->AddRef();
		CAutoRef<CExpression> apply(CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, left.Value(), inner, (*right_cols)[scope == 2 ? 1 : 0],
			scope == 6 ? COperator::EopScalarSubqueryExists : COperator::EopScalarSubqueryAny, on));
		CAutoRef<CExpression> source(CDSLMatchView::PexprColumnProject(mp, apply.Value(), left_cols));
		CAutoRef<CDSLRuleArray> candidates(index.PdrgpruleCandidates(mp, source.Value()));
		GPOS_UNITTEST_ASSERT(1 == candidates->Size());
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		const BOOL matched = CDSLMatcher(mp, rule.Value()).FMatch(
			rule->PfragSrc()->PopRoot(), source.Value(), model.Value());
		GPOS_UNITTEST_ASSERT(matched == (scope == 0));
		if (!matched) continue;
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
		CDSLInstantiator builder(mp);
		CAutoRef<CExpression> target(builder.PexprInstantiate(rule.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(nullptr != target.Value());
		CExpression *join = COperator::EopLogicalProject == target->Pop()->Eopid()
			? (*target)[0] : target.Value();
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == join->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CUtils::Equals((*join)[2], comparison.Value()));
		CExpression *input = (*(*join)[1])[0];
		if (pushed)
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == input->Pop()->Eopid() &&
				(*input)[1]->Matches(residual.Value()));
		// Column pruning is a required-column property in ORCA; the inner
		// join may expose additional columns but must preserve the source ones.
		GPOS_UNITTEST_ASSERT(target->DeriveOutputColumns()->ContainsAll(source->DeriveOutputColumns()));
		GPOS_UNITTEST_ASSERT(0 == target->DeriveOuterReferences()->Size());
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresTypedJoinSpineMembership),
		GPOS_UNITTEST_FUNC(EresTypedApplyMembership),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::EresUnittest_ExpressionBindings),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::EresUnittest_ProjectedExpressionBindings),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::EresUnittest_ExistentialInputDemand),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_PreApplyCorpusElimination),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_PostApplyCorpusElimination),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_PreApplyRepeatedInElimination),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_CorrelatedExistsCanonicalization),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::
						   EresUnittest_PostApplyCorrelatedExistsCanonicalization),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_PostApplyRepeatedInElimination),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_PushedDownJoinRemap),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_DecorrelatedSemiJoinRemap),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::EresUnittest_SemiJoinToInnerJoin),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::EresUnittest_PreApplyNestedResidual),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::EresUnittest_PreApplyIndependentResiduals),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_SemiJoinComputedKeyToInnerJoin),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_ResidualSemiJoinBindings),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_ResidualInSubTarget),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_ResidualExpressionBindings),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_RejectsCorrelatedSemiJoinView),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_RejectsSameSideSemiJoinPredicate),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_InSubAsSimpleFilterCarrier),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_PreApplyBelowBinaryJoinSpineRemap),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_RejectsNullSupplyingRoute),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_RejectsDifferentTable),
		GPOS_UNITTEST_FUNC(
			CDSLInSubTest::EresUnittest_PostApplyDistinctDrop),
		GPOS_UNITTEST_FUNC(CDSLInSubTest::EresUnittest_PostApplyIdentity)};
	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_ResidualExpressionBindings()
{
	// Exercise the shared predicate contract, not equivalence of these test
	// rewrites: source patterns, aliases and changed target residuals must each
	// mean what the template says, independently of the join kind.
	for (BOOL source_semi : {false, true})
	for (BOOL target_semi : {false, true})
	for (BOOL unique : {false, true})
	for (ULONG mode = 0; mode < 3; ++mode)
	for (ULONG scope = 0; scope < 3; ++scope)
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		std::string text = std::string(source_semi ? "InSubFilter" : "InnerJoin") +
			"<a0 a1 " + (mode == 2 ? "Not(p0)" : "p0") +
			" a2 a3>(Input<t0>,Input<t1>)|" +
			(target_semi ? "InSubFilter" : "InnerJoin") +
			"<a4 a5 " + (mode == 1 ? "Not(p0)" : "p1") +
			" a6 a7>(Input<t2>,Input<t3>)|t2 := t0;t3 := t1;"
			"a4 := a0;a5 := a1;" +
			(scope == 1 ? "a6 := a3;a7 := a2" : "a6 := a2;a7 := a3") +
			(mode == 1 ? "" : ";p1 := p0");
		CAutoRef<CDSLRule> rule(PruleParse(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *left_cols = nullptr, *right_cols = nullptr;
		// Real constant rows let key derivation run without synthetic table
		// metadata: one row is unique; two identical rows have no key.
		const auto input = [&](ULONG count, CColRefArray **columns) {
			*columns = GPOS_NEW(mp) CColRefArray(mp);
			(*columns)->Append(fix.PcrCreateInt4("k"));
			(*columns)->Append(fix.PcrCreateInt4("v"));
			auto *rows = GPOS_NEW(mp) IDatum2dArray(mp);
			for (ULONG i = 0; i < count; ++i)
			{
				auto *row = GPOS_NEW(mp) IDatumArray(mp);
				for (ULONG col = 0; col < 2; ++col)
				{
					CAutoRef<CExpression> value(CUtils::PexprScalarConstInt4(mp, 1));
					IDatum *datum = CScalarConst::PopConvert(value->Pop())->GetDatum();
					datum->AddRef();
					row->Append(datum);
				}
				rows->Append(row);
			}
			return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(mp, *columns, rows));
		};
		CExpression *left_input = input(unique ? 1 : 2, &left_cols);
		if (scope == 2)
		{
			CAutoRef<CExpression> outer_predicate(fix.PexprEqPred(
				(*left_cols)[0], fix.PcrCreateInt4("outside")));
			CExpression *dependent = fix.PexprLogicalSelect(left_input, outer_predicate.Value());
			left_input->Release();
			left_input = dependent;
		}
		CAutoRef<CExpression> left(left_input);
		CAutoRef<CExpression> right(input(2, &right_cols));
		CAutoRef<CExpression> key(fix.PexprEqPred((*left_cols)[0], (*right_cols)[0]));
		CAutoRef<CExpression> atom(fix.PexprEqPred((*left_cols)[1], (*left_cols)[0]));
		atom->AddRef();
		CAutoRef<CExpression> negated(CUtils::PexprNegate(mp, atom.Value()));
		CAutoRef<CExpression> predicate(CPredicateUtils::PexprConjunction(
			mp, key.Value(), mode == 2 ? negated.Value() : atom.Value()));
		CExpression *source = nullptr;
		if (source_semi)
		{
			left->AddRef();
			right->AddRef();
			predicate->AddRef();
			source = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalLeftSemiJoin(mp, CXform::ExfLeftSemiJoin2InnerJoin),
				left.Value(), right.Value(), predicate.Value());
		}
		else
			source = fix.PexprLogicalInnerJoin(left.Value(), right.Value(), predicate.Value());
		CAutoRef<CExpression> source_ref(source);
		if (source_semi && scope == 0)
		{
			const auto separator = text.find('|');
			const std::string wrapped = "Proj*<a8 s0>(" + text.substr(0, separator) +
				")" + text.substr(separator);
			CAutoRef<CDSLRule> dedup_rule(PruleParse(mp, wrapped.c_str()));
			GPOS_UNITTEST_ASSERT(nullptr != dedup_rule.Value());
			CAutoRef<CDSLModel> dedup_model(GPOS_NEW(mp) CDSLModel(mp));
			CDSLMatcher dedup_matcher(mp, dedup_rule.Value());
			// A unique input does not materialize a missing DISTINCT source node.
			GPOS_UNITTEST_ASSERT(!dedup_matcher.FMatch(dedup_rule->PfragSrc()->PopRoot(),
				source, dedup_model.Value()));
			CAutoRef<CExpression> explicit_dedup(fix.PexprLogicalGbAgg(source, left_cols));
			CDSLRulePrefixIndex index(mp);
			index.Insert(dedup_rule.Value(), 0, explicit_dedup->Pop()->Eopid());
			CAutoRef<CDSLRuleArray> candidates(index.PdrgpruleCandidates(mp, explicit_dedup.Value()));
			GPOS_UNITTEST_ASSERT(candidates->Size() == 1);
		}
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		CDSLMatcher matcher(mp, rule.Value());
		CDSLConstraintChecker checker(mp);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model.Value());
		if (scope == 2 && source_semi)
		{
			GPOS_UNITTEST_ASSERT(!matched);
			continue;
		}
		GPOS_UNITTEST_ASSERT(matched);
		GPOS_UNITTEST_ASSERT(checker.FCheck(rule.Value(), model.Value()));
		CDSLInstantiator instantiator(mp);
		CAutoRef<CExpression> target(instantiator.PexprInstantiate(rule.Value(), model.Value()));
		if (scope == 1 || (scope == 2 && target_semi))
		{
			GPOS_UNITTEST_ASSERT(nullptr == target.Value());
			continue;
		}
		GPOS_UNITTEST_ASSERT(nullptr != target.Value());
		GPOS_UNITTEST_ASSERT(target->Pop()->Eopid() == (target_semi
			? COperator::EopLogicalLeftSemiJoin : COperator::EopLogicalInnerJoin));
		CAutoRef<CExpressionArray> conjuncts(
			CPredicateUtils::PdrgpexprConjuncts(mp, (*target)[2]));
		CExpression *expected = mode == 1 ? negated.Value() : atom.Value();
		GPOS_UNITTEST_ASSERT(conjuncts->Size() == 2 &&
			(((*conjuncts)[0]->Matches(key.Value()) && (*conjuncts)[1]->Matches(expected)) ||
			 ((*conjuncts)[1]->Matches(key.Value()) && (*conjuncts)[0]->Matches(expected))));
		if (target_semi && source_semi)
			GPOS_UNITTEST_ASSERT(CLogicalLeftSemiJoin::PopConvert(target->Pop())->OriginXform() ==
				CXform::ExfLeftSemiJoin2InnerJoin);
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_ResidualInSubTarget()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("insub_target_left", 2, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("insub_target_right", 2, &pdrgpcrRight, 0);
	CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]));
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[1], (*pdrgpcrLeft)[0]));
	CExpression *pexprPred =
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj);
	CExpression *pexprJoin = fix.PexprLogicalInnerJoin(
		pexprLeft, pexprRight, pexprPred);
	pexprLeft->Release();
	pexprRight->Release();
	pexprPred->Release();

	CDSLRule *prule =
		PruleParse(mp, GPOPT_DSL_RESIDUAL_INSUB_TARGET_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin,
							 pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiJoin ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(3 == (*pexprTarget)[2]->DeriveUsedColumns()->Size());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprJoin->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_ResidualSemiJoinBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("semi_residual_left", 2, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("semi_residual_right", 2, &pdrgpcrRight, 0);
	CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]));
	// A same-side equality is not a cross-child key and must remain in the
	// residual predicate, exercising the same generic splitter without relying
	// on additional comparison metadata in the lightweight fixture.
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[1], (*pdrgpcrLeft)[0]));
	CExpression *pexprPred =
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj);
	CExpression *pexprSemi = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprLeft, pexprRight,
		pexprPred);

	CDSLRule *prule =
		PruleParse(mp, GPOPT_DSL_RESIDUAL_INSUB_MATCH_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSemi,
							 pmodel));
	const CDSLOp *popInSub = prule->PfragSrc()->PopRoot();
	CDSLSymbolArray *pdrgpsym = popInSub->Pdrgpsym();
	GPOS_UNITTEST_ASSERT(1 == pmodel->PdrgpcrAttrs((*pdrgpsym)[0])->Size());
	GPOS_UNITTEST_ASSERT(1 == pmodel->PdrgpcrAttrs((*pdrgpsym)[1])->Size());
	GPOS_UNITTEST_ASSERT(2 == pmodel->PexprPred((*pdrgpsym)[2])
					 ->DeriveUsedColumns()
					 ->Size());
	GPOS_UNITTEST_ASSERT(2 == pmodel->PdrgpcrAttrs((*pdrgpsym)[3])->Size());
	GPOS_UNITTEST_ASSERT(0 == pmodel->PdrgpcrAttrs((*pdrgpsym)[4])->Size());
	pmodel->Release();
	prule->Release();
	pexprSemi->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_SemiJoinToInnerJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("semi_to_inner_left", 2, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("semi_to_inner_right", 2, &pdrgpcrRight, 0);
	CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]));
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[1], (*pdrgpcrRight)[1]));
	CExpression *pexprSemiPred =
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj);
	CExpression *pexprSemi = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprLeft, pexprRight,
		pexprSemiPred);
	CColRefArray *pdrgpcrProject = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProject->Append((*pdrgpcrLeft)[0]);
	CExpression *pexprSource =
		fix.PexprLogicalProject(pexprSemi, pdrgpcrProject);
	pdrgpcrProject->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_SEMIJOIN_TO_INNERJOIN_RULE);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							 pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalProject == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				(*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg ==
				(*(*pexprTarget)[0])[1]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(2 == CLogicalGbAgg::PopConvert(
						 (*(*pexprTarget)[0])[1]->Pop())
						 ->Pdrgpcr()
						 ->Size());
	CExpression *pexprTargetPred = (*(*pexprTarget)[0])[2];
	GPOS_UNITTEST_ASSERT(4 == pexprTargetPred->DeriveUsedColumns()->Size());
	GPOS_UNITTEST_ASSERT(pexprTargetPred->DeriveUsedColumns()->FMember(
		(*pdrgpcrLeft)[0]));
	GPOS_UNITTEST_ASSERT(pexprTargetPred->DeriveUsedColumns()->FMember(
		(*pdrgpcrLeft)[1]));
	GPOS_UNITTEST_ASSERT(pexprTargetPred->DeriveUsedColumns()->FMember(
		(*pdrgpcrRight)[0]));
	GPOS_UNITTEST_ASSERT(pexprTargetPred->DeriveUsedColumns()->FMember(
		(*pdrgpcrRight)[1]));

	// The same proved Proj(InSub) rule must also run at the memo's bare
	// SemiJoin group, where ORCA represents column pruning as required columns
	// rather than a logical Project node.
	CDSLModel *pmodelIdentity = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSemi,
							 pmodelIdentity));
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodelIdentity));
	CDSLInstantiator identityInstantiator(mp);
	CExpression *pexprIdentityTarget =
		identityInstantiator.PexprInstantiate(prule, pmodelIdentity);
	GPOS_UNITTEST_ASSERT(nullptr != pexprIdentityTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				pexprIdentityTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg ==
				(*pexprIdentityTarget)[1]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(2 == CLogicalGbAgg::PopConvert(
						 (*pexprIdentityTarget)[1]->Pop())
						 ->Pdrgpcr()
						 ->Size());
	pexprIdentityTarget->Release();
	pmodelIdentity->Release();

	// The explicit-binding sibling must preserve both equality columns and the
	// original comparison tree when it introduces the same inner dedup.
	CDSLRule *typed = PruleParse(mp, GPOPT_DSL_TYPED_SEMIJOIN_TO_INNERJOIN_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != typed);
	for (CExpression *input : {pexprSource, pexprSemi})
	{
		CDSLModel *typedModel = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), input, typedModel));
		GPOS_UNITTEST_ASSERT(checker.FCheck(typed, typedModel));
		CDSLInstantiator typedInstantiator(mp);
		CExpression *target = typedInstantiator.PexprInstantiate(typed, typedModel);
		GPOS_UNITTEST_ASSERT(nullptr != target);
		if (input == pexprSemi)
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == target->Pop()->Eopid());
		CExpression *join = COperator::EopLogicalProject == target->Pop()->Eopid() ? (*target)[0] : target;
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == join->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT((*join)[2]->Matches(pexprSemiPred));
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == (*join)[1]->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CColRef::Equals(pdrgpcrRight,
			CLogicalGbAgg::PopConvert((*join)[1]->Pop())->Pdrgpcr()));
		// The native semijoin groups on both equality columns without marking a minimal key.
		GPOS_UNITTEST_ASSERT(nullptr == CLogicalGbAgg::PopConvert((*join)[1]->Pop())->PdrgpcrMinimal());
		target->Release();
		typedModel->Release();
	}
	// Representation adapters must not broaden IN to effectful inputs,
	// residual conditions or correlations outside the captured left input.
	for (ULONG shape = 0; shape < 3; ++shape)
	{
		pexprLeft->AddRef();
		pexprRight->AddRef();
		CExpression *right = 0 == shape
			? CUtils::PexprLimit(mp, pexprRight, 0, 1) : pexprRight;
		CExpression *predicate = nullptr;
		if (2 == shape)
			predicate = fix.PexprEqPred(fix.PcrCreateInt4("outside"), (*pdrgpcrRight)[0]);
		else
		{
			pexprSemiPred->AddRef();
			predicate = pexprSemiPred;
			if (1 == shape)
			{
				CExpressionArray *conjuncts = GPOS_NEW(mp) CExpressionArray(mp);
				conjuncts->Append(predicate);
				conjuncts->Append(fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrLeft)[1]));
				predicate = CPredicateUtils::PexprConjunction(mp, conjuncts);
			}
		}
		CExpression *unsafe = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprLeft, right, predicate);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(!CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), unsafe, model));
		model->Release();
		unsafe->Release();
	}
	typed->Release();

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprSemi->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PreApplyNestedResidual()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	// Exercise both a real Project and the Project/Agg shell used for aggregate
	// queries. The same unchanged rule must preserve the WHERE predicate below
	// that shell even though its target eliminates the InSub operator.
	for (ULONG ulCase = 0; ulCase < 5; ulCase++)
	{
		const BOOL aggregate = 1 == ulCase;
		const BOOL implicit_project = 3 <= ulCase;
		CColRefArray *pdrgpcrOuter = nullptr;
		CExpression *pexprOuter =
			fix.PexprLogicalGet("residual_outer", 2, &pdrgpcrOuter, 0);
		CColRefArray *pdrgpcrInner = nullptr;
		CExpression *pexprInner =
			fix.PexprLogicalGet("residual_inner", 2, &pdrgpcrInner, 0);
		if (4 == ulCase) pexprInner = CUtils::PexprLimit(mp, pexprInner, 0, 1);
		CExpression *pexprResidual = fix.PexprPredAtom((*pdrgpcrOuter)[1]);
		CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
		pdrgpexprConj->Append(PexprScalarAny(
			mp, fix, pexprInner, (*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]));
		pexprResidual->AddRef();
		pdrgpexprConj->Append(pexprResidual);
		CExpression *pexprRel = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter,
			CPredicateUtils::PexprConjunction(mp, pdrgpexprConj));
		CColRefArray *pdrgpcrOutput = GPOS_NEW(mp) CColRefArray(mp);
		if (aggregate)
		{
			CColRefArray *pdrgpcrGrouping = GPOS_NEW(mp) CColRefArray(mp);
			CColRef *pcrMax = fix.PcrCreateInt4("residual_max");
			CExpression *pexprAgg = fix.PexprLogicalGbAgg(
				pexprRel, pdrgpcrGrouping, pcrMax, (*pdrgpcrOuter)[0]);
			pdrgpcrGrouping->Release();
			pexprRel->Release();
			pexprRel = pexprAgg;
			pdrgpcrOutput->Append(pcrMax);
		}
		else
		{
			pdrgpcrOutput->Append((*pdrgpcrOuter)[0]);
		}
		CExpression *pexprSource = implicit_project ? pexprRel
			: fix.PexprLogicalProject(pexprRel, pdrgpcrOutput);
		pdrgpcrOutput->Release();
		if (!implicit_project) pexprRel->Release();
		CDSLRule *prule = PruleParse(mp, 2 <= ulCase
			? GPOPT_DSL_TYPED_SEMIJOIN_TO_INNERJOIN_RULE
			: GPOPT_DSL_SEMIJOIN_TO_INNERJOIN_RULE);
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		const BOOL matched = matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel);
		GPOS_UNITTEST_ASSERT(matched == (4 != ulCase));
		if (!matched)
		{
			pmodel->Release();
			prule->Release();
			pexprSource->Release();
			pexprResidual->Release();
			continue;
		}
		CDSLConstraintChecker checker(mp);
		GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
		CDSLInstantiator instantiator(mp);
		CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
		CExpression *pexprJoin = implicit_project ? pexprTarget : (*pexprTarget)[0];
		if (aggregate)
		{
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == pexprJoin->Pop()->Eopid());
			pexprJoin = (*pexprJoin)[0];
		}
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == pexprJoin->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == (*pexprJoin)[0]->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT((*(*pexprJoin)[0])[1]->Matches(pexprResidual));
		GPOS_UNITTEST_ASSERT(pexprTarget->DeriveOuterReferences()->Size() == 0);
		pexprTarget->Release();
		pmodel->Release();
		prule->Release();
		pexprSource->Release();
		pexprResidual->Release();
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PreApplyIndependentResiduals()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CExpression *inputs[3];
	CColRefArray *columns[3];
	for (ULONG ul = 0; ul < 3; ul++)
	{
		inputs[ul] = fix.PexprLogicalGet("nested_residual", 2, &columns[ul], 0);
	}
	CExpression *predicates[2] = {fix.PexprPredAtom((*columns[0])[1]),
									fix.PexprPredAtom((*columns[1])[1])};
	CExpression *pexprSource = inputs[2];
	for (ULONG ul = 2; ul > 0; ul--)
	{
		CExpressionArray *conjuncts = GPOS_NEW(mp) CExpressionArray(mp);
		conjuncts->Append(PexprScalarAny(
			mp, fix, pexprSource, (*columns[ul - 1])[0], (*columns[ul])[0]));
		predicates[ul - 1]->AddRef();
		conjuncts->Append(predicates[ul - 1]);
		pexprSource = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CLogicalSelect(mp), inputs[ul - 1],
			CPredicateUtils::PexprConjunction(mp, conjuncts));
	}
	CDSLRule *prule = PruleParse(mp,
		"InSubFilter<a0>(Input<t0>,InSubFilter<a1>(Input<t1>,Input<t2>))|"
		"InSubFilter<a2>(Input<t3>,InSubFilter<a3>(Input<t4>,Input<t5>))|"
		"TableEq(t3,t0);TableEq(t4,t1);TableEq(t5,t2);AttrsEq(a2,a0);AttrsEq(a3,a1)");
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	CExpression *pexprLevel = pexprTarget;
	for (ULONG ul = 0; ul < 2; ul++)
	{
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn == pexprLevel->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == (*pexprLevel)[0]->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT((*(*pexprLevel)[0])[1]->Matches(predicates[ul]));
		pexprLevel = (*pexprLevel)[1];
	}
	GPOS_UNITTEST_ASSERT(pexprTarget->DeriveOuterReferences()->Size() == 0);
	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	// Explicit SELECT captures preserve the membership value even when each
	// underlying relation has additional columns. Exercise both nested carriers
	// and the optional ordered expression-list slot; this is not a registry rule.
	CDSLRule *typed = PruleParse(mp,
		"InSubFilter<a0>(Input<t0>,Proj<a4 s0 e0>(InSubFilter<a1>(Input<t1>,Proj<a5 s1 e1>(Input<t2>))))|"
		"InSubFilter<a2>(Input<t3>,Proj<a6 s2 e2>(InSubFilter<a3>(Input<t4>,Proj<a7 s3 e3>(Input<t5>))))|"
		"t3 := t0;t4 := t1;t5 := t2;a2 := a0;a3 := a1;"
		"a6 := a4;s2 := s0;e2 := e0;a7 := a5;s3 := s1;e3 := e1");
	CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), pexprSource, model));
	GPOS_UNITTEST_ASSERT(checker.FCheck(typed, model));
	CDSLInstantiator builder(mp);
	CExpression *target = builder.PexprInstantiate(typed, model);
	GPOS_UNITTEST_ASSERT(nullptr != target);
	CExpression *level = target;
	for (ULONG ul = 0; ul < 2; ul++)
	{
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == level->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == (*level)[0]->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT((*(*level)[0])[1]->Matches(predicates[ul]));
		CExpression *any = (*level)[1];
		GPOS_UNITTEST_ASSERT(CDSLMatchView::FPlainEqAny(any));
		GPOS_UNITTEST_ASSERT(CScalarSubqueryAny::PopConvert(any->Pop())->Pcr() == (*columns[ul + 1])[0]);
		level = (*any)[0];
		while (COperator::EopLogicalProject == level->Pop()->Eopid())
		{
			GPOS_UNITTEST_ASSERT(0 == (*level)[1]->Arity());
			level = (*level)[0];
		}
	}
	GPOS_UNITTEST_ASSERT(0 == target->DeriveOuterReferences()->Size());
	target->Release();
	model->Release();
	typed->Release();
	pexprSource->Release();
	predicates[0]->Release();
	predicates[1]->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_SemiJoinComputedKeyToInnerJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("semi_expr_left", 1, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("semi_expr_right", 1, &pdrgpcrRight, 0);

	// Model SELECT coalesce(r.k, r.k): the attrs binding is r.k, while the
	// schema binding is the separately defined computed column. Proj* must
	// preserve this scalar tree and deduplicate its result, not r.k directly.
	CColRef *pcrComputed = fix.PcrCreateInt4("computed_key");
	IMDId *pmdidType = (*pdrgpcrRight)[0]->RetrieveType()->MDId();
	pmdidType->AddRef();
	CExpression *pexprCoalesce = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarCoalesce(mp, pmdidType),
		CUtils::PexprScalarIdent(mp, (*pdrgpcrRight)[0]),
		CUtils::PexprScalarIdent(mp, (*pdrgpcrRight)[0]));
	CExpression *pexprProjectElem = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectElement(mp, pcrComputed),
		pexprCoalesce);
	CExpressionArray *pdrgpexprElems = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprElems->Append(pexprProjectElem);
	CExpression *pexprProjectList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprElems);
	CExpression *pexprRightProject = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), pexprRight, pexprProjectList);

	CExpression *pexprSemiPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], pcrComputed);
	CExpression *pexprSemi = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprLeft,
		pexprRightProject, pexprSemiPred);
	CColRefArray *pdrgpcrTop = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrTop->Append((*pdrgpcrLeft)[0]);
	CExpression *pexprSource = fix.PexprLogicalProject(pexprSemi, pdrgpcrTop);
	pdrgpcrTop->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_SEMIJOIN_TO_INNERJOIN_RULE);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							 pmodel));
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalProject == pexprTarget->Pop()->Eopid());
	CExpression *pexprJoin = (*pexprTarget)[0];
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == pexprJoin->Pop()->Eopid());
	CExpression *pexprDedup = (*pexprJoin)[1];
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == pexprDedup->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(1 == CLogicalGbAgg::PopConvert(pexprDedup->Pop())
						 ->Pdrgpcr()
						 ->Size());
	GPOS_UNITTEST_ASSERT(pcrComputed == (*CLogicalGbAgg::PopConvert(pexprDedup->Pop())
								 ->Pdrgpcr())[0]);
	CExpression *pexprComputedProject = (*pexprDedup)[0];
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalProject ==
				pexprComputedProject->Pop()->Eopid());
	CExpression *pexprComputedScalar = (*(*pexprComputedProject)[1])[0];
	GPOS_UNITTEST_ASSERT(COperator::EopScalarCoalesce ==
				(*pexprComputedScalar)[0]->Pop()->Eopid());

	// The registered binding rule must preserve the selected value before
	// and after unnesting, not rebuild equality on COALESCE's dependency.
	pexprRightProject->AddRef();
	CExpression *any = PexprScalarAny(mp, fix, pexprRightProject,
		(*pdrgpcrLeft)[0], pcrComputed);
	CExpression *selected = fix.PexprLogicalSelect(pexprLeft, any);
	CExpression *scalarSource = fix.PexprLogicalProject(selected, pdrgpcrLeft);
	any->Release();
	selected->Release();
	CDSLRule *typed = PruleParse(mp, GPOPT_DSL_TYPED_SEMIJOIN_TO_INNERJOIN_RULE);
	for (CExpression *source : {pexprSource, scalarSource})
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(checker.FCheck(typed, model));
		CDSLInstantiator builder(mp);
		CExpression *target = builder.PexprInstantiate(typed, model);
		GPOS_UNITTEST_ASSERT(nullptr != target);
		CExpression *join = (*target)[0];
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == join->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT((*join)[2]->Matches(pexprSemiPred));
		CExpression *dedup = (*join)[1];
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == dedup->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(pcrComputed == (*CLogicalGbAgg::PopConvert(dedup->Pop())->Pdrgpcr())[0]);
		GPOS_UNITTEST_ASSERT((*dedup)[0]->Matches(pexprRightProject));
		target->Release();
		model->Release();
	}
	typed->Release();
	scalarSource->Release();

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprSemi->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_RejectsCorrelatedSemiJoinView()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("semi_corr_left", 1, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("semi_corr_right", 1, &pdrgpcrRight, 0);
	CColRef *pcrExternal = fix.PcrCreateInt4("external_key");
	CExpression *pexprCorrelation =
		fix.PexprEqPred((*pdrgpcrRight)[0], pcrExternal);
	CExpression *pexprCorrelatedRight =
		fix.PexprLogicalSelect(pexprRight, pexprCorrelation);
	CExpression *pexprSemiPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprSemi = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprLeft,
		pexprCorrelatedRight, pexprSemiPred);
	CColRefArray *pdrgpcrTop = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrTop->Append((*pdrgpcrLeft)[0]);
	CExpression *pexprSource = fix.PexprLogicalProject(pexprSemi, pdrgpcrTop);
	pdrgpcrTop->Release();

	GPOS_UNITTEST_ASSERT(0 < pexprSemi->DeriveOuterReferences()->Size());
	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_SEMIJOIN_TO_INNERJOIN_RULE);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							  pmodel));

	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprSemi->Release();
	pexprCorrelation->Release();
	pexprRight->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_RejectsSameSideSemiJoinPredicate()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("semi_same_left", 1, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("semi_same_right", 2, &pdrgpcrRight, 0);
	CExpression *pexprInnerOnlyPred =
		fix.PexprEqPred((*pdrgpcrRight)[0], (*pdrgpcrRight)[1]);
	CExpression *pexprSemi = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprLeft, pexprRight,
		pexprInnerOnlyPred);
	CColRefArray *pdrgpcrTop = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrTop->Append((*pdrgpcrLeft)[0]);
	CExpression *pexprSource = fix.PexprLogicalProject(pexprSemi, pdrgpcrTop);
	pdrgpcrTop->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_SEMIJOIN_TO_INNERJOIN_RULE);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							  pmodel));

	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprSemi->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_DecorrelatedSemiJoinRemap()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("semi_left", 1, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("semi_right", 1, &pdrgpcrRight, 0);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet("semi_inner", 1, &pdrgpcrInner, 0);
	CExpression *pexprJoinPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprJoinPred);
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoinPred->Release();
	CExpression *pexprSemiPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrInner)[0]);
	pexprJoin->AddRef();
	pexprInner->AddRef();
	pexprSemiPred->AddRef();
	CExpression *pexprSource = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprJoin, pexprInner,
		pexprSemiPred);

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_INSUB_JOIN_REMAP_RULE);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								 pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiJoin ==
				pexprTarget->Pop()->Eopid());
	CColRefSet *pcrsPred = (*pexprTarget)[2]->DeriveUsedColumns();
	GPOS_UNITTEST_ASSERT(!pcrsPred->FMember((*pdrgpcrLeft)[0]));
	GPOS_UNITTEST_ASSERT(pcrsPred->FMember((*pdrgpcrRight)[0]));
	GPOS_UNITTEST_ASSERT(pcrsPred->FMember((*pdrgpcrInner)[0]));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprSemiPred->Release();
	pexprInner->Release();
	pexprJoin->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_InSubAsSimpleFilterCarrier()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("carrier_left", 1, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("carrier_right", 1, &pdrgpcrRight, 0);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet("carrier_inner", 1, &pdrgpcrInner, 0);
	CExpression *pexprJoinPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprJoinPred);
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoinPred->Release();
	CExpression *pexprInPred =
		fix.PexprEqPred((*pdrgpcrRight)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprJoin, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAny, pexprInPred);

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_FILTER_CARRIER_REMAP_RULE);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								 pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				(*pexprTarget)[0]->Pop()->Eopid());
	CColRefSet *pcrsPred = (*pexprTarget)[2]->DeriveUsedColumns();
	GPOS_UNITTEST_ASSERT(pcrsPred->FMember((*pdrgpcrLeft)[0]));
	GPOS_UNITTEST_ASSERT(!pcrsPred->FMember((*pdrgpcrRight)[0]));
	GPOS_UNITTEST_ASSERT(pcrsPred->FMember((*pdrgpcrInner)[0]));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PushedDownJoinRemap()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("insub_join_left", 2, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("insub_join_right", 2, &pdrgpcrRight, 0);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet("insub_join_inner", 2, &pdrgpcrInner, 0);

	CExpression *pexprInPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprPushedApply =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprLeft, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAny, pexprInPred);
	CColRefArray *pdrgpcrLojRight = nullptr;
	CExpression *pexprLojRight =
		fix.PexprLogicalGet("insub_loj_right", 1, &pdrgpcrLojRight, 0);
	CExpression *pexprLojPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrLojRight)[0]);
	CExpression *pexprLoj = fix.PexprLogicalLeftOuterJoin(
		pexprPushedApply, pexprLojRight, pexprLojPred);
	CExpression *pexprJoinPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprSource = fix.PexprLogicalInnerJoin(
		pexprLoj, pexprRight, pexprJoinPred);
	pexprLoj->Release();
	pexprLojPred->Release();
	pexprLojRight->Release();
	pexprPushedApply->Release();
	pexprRight->Release();
	pexprJoinPred->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_INSUB_JOIN_REMAP_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));

	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				(*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftOuterJoin ==
				(*(*pexprTarget)[0])[0]->Pop()->Eopid());
	CColRefSet *pcrsPred = (*pexprTarget)[2]->DeriveUsedColumns();
	GPOS_UNITTEST_ASSERT(!pcrsPred->FMember((*pdrgpcrLeft)[0]));
	GPOS_UNITTEST_ASSERT(pcrsPred->FMember((*pdrgpcrRight)[0]));
	GPOS_UNITTEST_ASSERT(pcrsPred->FMember((*pdrgpcrInner)[0]));
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_RejectsNullSupplyingRoute()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrPreserved = nullptr;
	CExpression *pexprPreserved = fix.PexprLogicalGet(
		"insub_loj_preserved", 1, &pdrgpcrPreserved, 0);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("insub_loj_nullable", 1, &pdrgpcrOuter, 0);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet("insub_loj_inner", 1, &pdrgpcrInner, 0);
	CExpression *pexprInPred =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprApply =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAny, pexprInPred);
	CExpression *pexprLojPred =
		fix.PexprEqPred((*pdrgpcrPreserved)[0], (*pdrgpcrOuter)[0]);
	CExpression *pexprLoj = fix.PexprLogicalLeftOuterJoin(
		pexprPreserved, pexprApply, pexprLojPred);
	pexprPreserved->Release();
	pexprApply->Release();
	pexprLojPred->Release();
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("insub_route_right", 1, &pdrgpcrRight, 0);
	CExpression *pexprJoinPred =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprSource =
		fix.PexprLogicalInnerJoin(pexprLoj, pexprRight, pexprJoinPred);
	pexprLoj->Release();
	pexprRight->Release();
	pexprJoinPred->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_INSUB_JOIN_REMAP_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								pmodel));

	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PreApplyBelowBinaryJoinSpineRemap()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("insub_nary_left", 1, &pdrgpcrLeft, 0);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet("insub_nary_subquery", 1, &pdrgpcrInner, 0);
	// Keep one local ref while ScalarSubqueryAny owns the other.
	pexprInner->AddRef();
	CExpression *pexprAny = PexprScalarAny(
		mp, fix, pexprInner, (*pdrgpcrLeft)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprSelect = fix.PexprLogicalSelect(pexprLeft, pexprAny);
	pexprLeft->Release();
	pexprAny->Release();

	CColRefArray *pdrgpcrNestedRight = nullptr;
	CExpression *pexprNestedRight = fix.PexprLogicalGet(
		"insub_binary_sibling", 1, &pdrgpcrNestedRight, 0);
	CExpression *pexprNestedPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrNestedRight)[0]);
	CExpression *pexprNested = fix.PexprLogicalInnerJoin(
		pexprSelect, pexprNestedRight, pexprNestedPred);
	pexprSelect->Release();
	pexprNestedRight->Release();
	pexprNestedPred->Release();

	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("insub_nary_root_right", 1, &pdrgpcrRight, 0);
	CExpression *pexprRootPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprSource =
		fix.PexprLogicalInnerJoin(pexprNested, pexprRight, pexprRootPred);
	pexprNested->Release();
	pexprRight->Release();
	pexprRootPred->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_INSUB_JOIN_REMAP_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				(*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				(*(*pexprTarget)[0])[0]->Pop()->Eopid());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInner->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_CorrelatedExistsCanonicalization()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	// Both aliases use a nullable table. The correlated equality implies that
	// only non-null key values can pass; the representation adapter must make
	// those guards explicit before an InSub-elimination rule removes the
	// subquery.
	CTableDescriptor *ptabdesc = fix.PtabdescCreate(
		"correlated_exists_same", 2, 0 /*key*/, true /*nullable*/);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter = fix.PexprLogicalGet(
		ptabdesc, "correlated_exists_outer", &pdrgpcrOuter);
	ptabdesc->AddRef();
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner = fix.PexprLogicalGet(
		ptabdesc, "correlated_exists_inner", &pdrgpcrInner);

	CExpression *pexprEq =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprInnerSelect =
		fix.PexprLogicalSelect(pexprInner, pexprEq);
	pexprEq->Release();
	pexprInner->Release();
	CColRefArray *pdrgpcrExistsProject =
		GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrExistsProject->Append((*pdrgpcrInner)[1]);
	CExpression *pexprExistsProject =
		fix.PexprLogicalProject(pexprInnerSelect, pdrgpcrExistsProject);
	pdrgpcrExistsProject->Release();
	pexprInnerSelect->Release();
	CExpression *pexprExists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), pexprExistsProject);
	CExpression *pexprSource =
		fix.PexprLogicalSelect(pexprOuter, pexprExists);
	pexprOuter->Release();
	pexprExists->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_CORPUS_INSUB_ELIM_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));

	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(CPredicateUtils::FNotNullCheckOnColumn(
		(*pexprTarget)[1], (*pdrgpcrOuter)[0]));
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	// The registered binding rule must share the correlated EXISTS view, not
	// require native decorrelation before it can replace membership with Join.
	CDSLRule *typed = PruleParse(mp, GPOPT_DSL_TYPED_SEMIJOIN_TO_INNERJOIN_RULE);
	(*pexprSource)[0]->AddRef();
	pexprExistsProject->AddRef();
	CExpression *apply = CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(mp,
		(*pexprSource)[0], pexprExistsProject, (*pdrgpcrInner)[0], COperator::EopScalarSubqueryExists);
	for (CExpression *input : {pexprSource, apply})
	{
		CExpression *projected = fix.PexprLogicalProject(input, pdrgpcrOuter);
		CDSLModel *typedModel = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), projected, typedModel));
		GPOS_UNITTEST_ASSERT(checker.FCheck(typed, typedModel));
		CDSLInstantiator typedBuilder(mp);
		CExpression *typedTarget = typedBuilder.PexprInstantiate(typed, typedModel);
		GPOS_UNITTEST_ASSERT(nullptr != typedTarget);
		CExpression *join = (*typedTarget)[0];
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin == join->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(0 == typedTarget->DeriveOuterReferences()->Size());
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == (*join)[0]->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CPredicateUtils::FNotNullCheckOnColumn((*(*join)[0])[1], (*pdrgpcrOuter)[0]));
		CExpression *inner = (*(*join)[1])[0];
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == inner->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CPredicateUtils::FNotNullCheckOnColumn((*inner)[1], (*pdrgpcrInner)[0]));
		typedTarget->Release();
		typedModel->Release();
		projected->Release();
	}
	apply->Release();
	// A LIMIT, SRF target list, or correlation left below the extracted
	// equality must not be hidden by the membership representation adapter.
	for (ULONG shape = 0; shape < 3; ++shape)
	{
		pexprExistsProject->AddRef();
		CExpression *unsafeInner = pexprExistsProject;
		if (0 == shape)
			unsafeInner = CUtils::PexprLimit(mp, unsafeInner, 0, 1);
		else if (1 == shape)
			unsafeInner = CUtils::PexprAddProjection(mp, unsafeInner,
				fix.PexprGenerateSeries((*pdrgpcrInner)[0]));
		else
		{
			CExpression *outside = fix.PexprEqPred((*pdrgpcrInner)[0], fix.PcrCreateInt4("outside"));
			CExpression *both = CPredicateUtils::PexprConjunction(mp, (*pexprInnerSelect)[1], outside);
			CExpression *filtered = fix.PexprLogicalSelect((*pexprInnerSelect)[0], both);
			both->Release();
			outside->Release();
			unsafeInner->Release();
			unsafeInner = filtered;
		}
		CExpression *exists = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubqueryExists(mp), unsafeInner);
		CExpression *select = fix.PexprLogicalSelect((*pexprSource)[0], exists);
		CExpression *source = fix.PexprLogicalProject(select, pdrgpcrOuter);
		exists->Release();
		select->Release();
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(!CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), source, model));
		model->Release();
		source->Release();
	}
	typed->Release();

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PostApplyCorrelatedExistsCanonicalization()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CTableDescriptor *ptabdesc = fix.PtabdescCreate(
		"correlated_exists_apply_same", 2, 0 /*key*/, true /*nullable*/);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuterGet = fix.PexprLogicalGet(
		ptabdesc, "correlated_exists_apply_outer", &pdrgpcrOuter);
	CExpression *pexprOuterNotNull = CUtils::PexprIsNotNull(
		mp, CUtils::PexprScalarIdent(mp, (*pdrgpcrOuter)[0]));
	CExpression *pexprOuter =
		fix.PexprLogicalSelect(pexprOuterGet, pexprOuterNotNull);
	pexprOuterGet->Release();
	pexprOuterNotNull->Release();

	ptabdesc->AddRef();
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet = fix.PexprLogicalGet(
		ptabdesc, "correlated_exists_apply_inner", &pdrgpcrInner);
	CExpression *pexprEq =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprInnerSelect =
		fix.PexprLogicalSelect(pexprInnerGet, pexprEq);
	pexprInnerGet->Release();
	pexprEq->Release();
	CColRefArray *pdrgpcrProject = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProject->Append((*pdrgpcrInner)[1]);
	CExpression *pexprInnerProject =
		fix.PexprLogicalProject(pexprInnerSelect, pdrgpcrProject);
	pdrgpcrProject->Release();
	pexprInnerSelect->Release();

	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(
			mp, pexprOuter, pexprInnerProject, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryExists);
	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_CORPUS_INSUB_ELIM_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));

	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(CPredicateUtils::FNotNullCheckOnColumn(
		(*pexprTarget)[1], (*pdrgpcrOuter)[0]));
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PostApplyCorpusElimination()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CTableDescriptor *ptabdesc =
		fix.PtabdescCreate("insub_apply_same", 2, 0, false);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuterGet =
		fix.PexprLogicalGet(ptabdesc, "insub_apply_same_outer", &pdrgpcrOuter);
	CExpression *pexprResidual = fix.PexprPredAtom((*pdrgpcrOuter)[1]);
	CExpression *pexprOuter =
		fix.PexprLogicalSelect(pexprOuterGet, pexprResidual);
	pexprOuterGet->Release();
	pexprResidual->Release();
	ptabdesc->AddRef();
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet(ptabdesc, "insub_apply_same_inner", &pdrgpcrInner);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAny, pexprPred);

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_CORPUS_INSUB_ELIM_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	// Same base table is insufficient: the outer Input includes a filter.
	GPOS_UNITTEST_ASSERT(!checker.FCheck(prule, pmodel));
	pmodel->Release();
	CExpression *pexprInnerResidual = fix.PexprPredAtom((*pdrgpcrInner)[1]);
	CExpression *pexprFilteredInner = fix.PexprLogicalSelect((*pexprSource)[1], pexprInnerResidual);
	pexprInnerResidual->Release();
	(*pexprSource)[0]->AddRef();
	(*pexprSource)[2]->AddRef();
	CExpression *pexprEqualInputs = CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
		mp, (*pexprSource)[0], pexprFilteredInner, (*pdrgpcrInner)[0],
		COperator::EopScalarSubqueryAny, (*pexprSource)[2]);
	pexprSource->Release();
	pexprSource = pexprEqualInputs;
	pmodel = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel));
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGet == (*pexprTarget)[0]->Pop()->Eopid());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PostApplyRepeatedInElimination()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("repeat_apply_outer", 2, &pdrgpcrOuter, 0);
	CTableDescriptor *ptabdescInner =
		fix.PtabdescCreate("repeat_apply_inner", 2, 0, false);
	CColRefArray *pdrgpcrInner0 = nullptr;
	CExpression *pexprInner0 = fix.PexprLogicalGet(
		ptabdescInner, "repeat_apply_inner_0", &pdrgpcrInner0);
	ptabdescInner->AddRef();
	CColRefArray *pdrgpcrInner1 = nullptr;
	CExpression *pexprInner1 = fix.PexprLogicalGet(
		ptabdescInner, "repeat_apply_inner_1", &pdrgpcrInner1);
	CExpression *pexprPred0 =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner0)[0]);
	CExpression *pexprApply0 =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprOuter, pexprInner0, (*pdrgpcrInner0)[0],
			COperator::EopScalarSubqueryAny, pexprPred0);
	CExpression *pexprPred1 =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner1)[0]);
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprApply0, pexprInner1, (*pdrgpcrInner1)[0],
			COperator::EopScalarSubqueryAny, pexprPred1);

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_REPEATED_IN_ELIM_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGet == (*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopScalarCmp == (*pexprTarget)[2]->Pop()->Eopid());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PreApplyRepeatedInElimination()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("repeat_outer", 2, &pdrgpcrOuter, 0);
	CTableDescriptor *ptabdescInner =
		fix.PtabdescCreate("repeat_inner", 2, 0, false);
	CColRefArray *pdrgpcrInner0 = nullptr;
	CExpression *pexprInner0 =
		fix.PexprLogicalGet(ptabdescInner, "repeat_inner_0", &pdrgpcrInner0);
	ptabdescInner->AddRef();
	CColRefArray *pdrgpcrInner1 = nullptr;
	CExpression *pexprInner1 =
		fix.PexprLogicalGet(ptabdescInner, "repeat_inner_1", &pdrgpcrInner1);

	pexprInner0->AddRef();
	CExpression *pexprAny0 = PexprScalarAny(
		mp, fix, pexprInner0, (*pdrgpcrOuter)[0], (*pdrgpcrInner0)[0]);
	pexprInner1->AddRef();
	CExpression *pexprAny1 = PexprScalarAny(
		mp, fix, pexprInner1, (*pdrgpcrOuter)[0], (*pdrgpcrInner1)[0]);
	CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
	pexprAny0->AddRef();
	pdrgpexprConj->Append(pexprAny0);
	pexprAny1->AddRef();
	pdrgpexprConj->Append(pexprAny1);
	CExpression *pexprWhere =
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj);
	CExpression *pexprSource = fix.PexprLogicalSelect(pexprOuter, pexprWhere);
	pexprOuter->Release();
	pexprWhere->Release();
	pexprAny0->Release();
	pexprAny1->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_REPEATED_IN_ELIM_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));

	// Consume two memberships from a nested AND. The other two terms must
	// still belong to the outer input, in their original order.
	CAutoRef<CExpression> first(fix.PexprEqConst((*pdrgpcrOuter)[0], 7));
	CAutoRef<CExpression> last(fix.PexprEqConst((*pdrgpcrOuter)[1], 8));
	CAutoRef<CExpression> prefix(
		CPredicateUtils::PexprConjunction(mp, first.Value(), (*pexprSource)[1]));
	CAutoRef<CExpression> guarded(
		CPredicateUtils::PexprConjunction(mp, prefix.Value(), last.Value()));
	CAutoRef<CExpression> withGuards(fix.PexprLogicalSelect((*pexprSource)[0], guarded.Value()));
	CAutoRef<CDSLModel> captures(GPOS_NEW(mp) CDSLModel(mp));
	const auto *pattern = prule->PfragSrc()->PopRoot();
	GPOS_UNITTEST_ASSERT(matcher.FMatch(pattern, withGuards.Value(), captures.Value()));
	const CDSLOp *base = (*(*pattern)[0])[0];
	CExpression *bound = captures->PexprTable((*base->Pdrgpsym())[0]);
	GPOS_UNITTEST_ASSERT(bound && COperator::EopLogicalSelect == bound->Pop()->Eopid() &&
		2 == (*bound)[1]->Arity() && (*(*bound)[1])[0] == first.Value() &&
		(*(*bound)[1])[1] == last.Value());

	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopScalarCmp == (*pexprTarget)[2]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	// Both flattened conjuncts must be captured separately. An identity here
	// checks the adapter round trip only; it is not registered as a rewrite.
	CDSLRule *typed = PruleParse(mp,
		"InSubFilter<a0>(InSubFilter<a1>(Input<t0>,Proj<a2 s0>(Input<t1>)),Proj<a3 s1>(Input<t2>))|"
		"InSubFilter<a4>(InSubFilter<a5>(Input<t3>,Proj<a6 s2>(Input<t4>)),Proj<a7 s3>(Input<t5>))|"
		"t3 := t0;t4 := t1;t5 := t2;a4 := a0;a5 := a1;a6 := a2;s2 := s0;a7 := a3;s3 := s1");
	CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), pexprSource, model));
	GPOS_UNITTEST_ASSERT(checker.FCheck(typed, model));
	CDSLInstantiator builder(mp);
	CExpression *target = builder.PexprInstantiate(typed, model);
	GPOS_UNITTEST_ASSERT(nullptr != target);
	CExpression *level = target;
	for (CColRef *selected : {(*pdrgpcrInner0)[0], (*pdrgpcrInner1)[0]})
	{
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == level->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CDSLMatchView::FPlainEqAny((*level)[1]));
		GPOS_UNITTEST_ASSERT(CScalarSubqueryAny::PopConvert((*level)[1]->Pop())->Pcr() == selected);
		level = (*level)[0];
	}
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGet == level->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(0 == target->DeriveOuterReferences()->Size());
	target->Release();
	model->Release();
	typed->Release();

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInner0->Release();
	pexprInner1->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_ExpressionBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PruleParse(mp,
		"InSubFilter<a0>(Input<t0>,Filter<p0 a1>(Input<t1>))|"
		"InSubFilter<a2>(Input<t2>,Filter<Not(Not(p0)) a3>(Input<t3>))|"
		"t2 := t0;t3 := t1;a2 := a0;a3 := a1");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	CDSLMatcher matcher(mp, rule);
	BOOL ok = true;
	for (ULONG shape = 0; shape < 8; shape++)
	{
		CExpression *outer = fix.PexprLogicalGet("binding_outer", 1);
		CExpression *inner = fix.PexprLogicalGet("binding_inner", 1 == shape ? 2 : 1);
		CColRef *left = outer->DeriveOutputColumns()->PcrFirst();
		CColRef *right = inner->DeriveOutputColumns()->PcrFirst();
		if (3 == shape)
			inner = CUtils::PexprLimit(mp, inner, 0, 1);
		if (5 == shape)
			inner = CUtils::PexprAddProjection(mp, inner, fix.PexprGenerateSeries(right));
		CExpression *pred = fix.PexprEqPred(right, right);
		CExpression *filtered = fix.PexprLogicalSelect(inner, pred);
		pred->Release();
		inner->Release();
		CExpression *any = PexprScalarAny(mp, fix, filtered, left, right);
		if (2 == shape)
		{
			// Used-column equality is not equality of the scalar argument.
			CScalarSubqueryAny *op = CScalarSubqueryAny::PopConvert(any->Pop());
			op->AddRef();
			filtered->AddRef();
			left->RetrieveType()->MDId()->AddRef();
			CExpression *computed = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarCoalesce(mp, left->RetrieveType()->MDId()),
				CUtils::PexprScalarIdent(mp, left), CUtils::PexprScalarConstInt4(mp, 0));
			any->Release();
			any = GPOS_NEW(mp) CExpression(mp, op, filtered, computed);
		}
		if (4 == shape || 6 <= shape)
		{
			CExpressionArray *conjuncts = GPOS_NEW(mp) CExpressionArray(mp);
			conjuncts->Append(any);
			if (6 == shape)
				conjuncts->Append(CUtils::PexprScalarEqCmp(mp,
					fix.PexprGenerateSeries(left), CUtils::PexprScalarConstInt4(mp, 1)));
			else if (7 == shape)
			{
				CExpression *sibling = fix.PexprLogicalGet("limited_sibling", 1);
				CColRef *key = sibling->DeriveOutputColumns()->PcrFirst();
				conjuncts->Append(PexprScalarAny(mp, fix,
					CUtils::PexprLimit(mp, sibling, 0, 1), left, key));
			}
			else
				conjuncts->Append(fix.PexprEqPred(left, left));
			any = CUtils::PexprScalarBoolOp(mp, CScalarBoolOp::EboolopAnd, conjuncts);
		}
		CExpression *source = fix.PexprLogicalSelect(outer, any);
		outer->Release();
		any->Release();
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		// Safe sibling predicates now share the ordinary IN decoder; unsafe
		// residuals must still reject even when the selected IN itself is safe.
		ok &= matched == (0 == shape || 4 == shape);
		if (matched)
		{
			CDSLConstraintChecker checker(mp);
			ok &= checker.FCheck(rule, model);
			CDSLInstantiator instantiator(mp);
			CExpression *target = instantiator.PexprInstantiate(rule, model);
			ok &= nullptr != target;
			if (nullptr != target)
			{
				CExpression *sourceAny = 4 == shape ? (*(*source)[1])[0] : (*source)[1];
				ok &= COperator::EopLogicalSelect == target->Pop()->Eopid() &&
					sourceAny->Pop()->Matches((*target)[1]->Pop()) &&
					!source->Matches(target) &&
					source->DeriveOutputColumns()->Equals(target->DeriveOutputColumns());
				if (4 == shape)
					ok &= COperator::EopLogicalSelect == (*target)[0]->Pop()->Eopid() &&
						(*(*target)[0])[1]->Matches((*(*source)[1])[1]);
				target->Release();
			}
			// A sole captured IN is not permission to guess a different inner
			// result column. The target must retain the exact selected output.
			CDSLRule *wrong = PruleParse(mp,
				"InSubFilter<a0>(Input<t0>,Filter<p0 a1>(Input<t1>))|"
				"InSubFilter<a2>(Input<t2>,Input<t3>)|"
				"t2 := t0;t3 := t0;a2 := a0");
			CDSLModel *wrongModel = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher wrongMatcher(mp, wrong);
			ok &= wrongMatcher.FMatch(wrong->PfragSrc()->PopRoot(), source, wrongModel);
			CExpression *wrongTarget = instantiator.PexprInstantiate(wrong, wrongModel);
			ok &= nullptr == wrongTarget;
			CRefCount::SafeRelease(wrongTarget);
			wrongModel->Release();
			wrong->Release();
		}
		model->Release();
		source->Release();
	}
	rule->Release();
	return ok ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_ProjectedExpressionBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PruleParse(mp,
		"InSubFilter<a0>(Input<t0>,Proj<a1 s0>(Filter<p0 a2>(Input<t1>)))|"
		"InSubFilter<a3>(Input<t2>,Proj<a4 s1>(Filter<Not(Not(p0)) a5>(Input<t3>)))|"
		"t2 := t0;t3 := t1;a3 := a0;a4 := a1;s1 := s0;a5 := a2");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	CDSLMatcher matcher(mp, rule);
	BOOL ok = true;
	for (ULONG shape = 0; shape < 3; shape++)
	{
		CExpression *outer = fix.PexprLogicalGet("projection_outer", 1);
		CColRefArray *columns = nullptr;
		CExpression *inner = fix.PexprLogicalGet("projection_inner", 2, &columns);
		CColRef *left = outer->DeriveOutputColumns()->PcrFirst();
		CColRef *selected = (*columns)[1];
		CExpression *pred = fix.PexprEqPred(selected, selected);
		CExpression *filtered = fix.PexprLogicalSelect(inner, pred);
		pred->Release();
		inner->Release();
		inner = filtered;
		if (0 != shape)
		{
			selected->RetrieveType()->MDId()->AddRef();
			CExpression *value = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarCoalesce(mp, selected->RetrieveType()->MDId()),
				CUtils::PexprScalarIdent(mp, selected), CUtils::PexprScalarConstInt4(mp, 0));
			inner = CUtils::PexprAddProjection(mp, inner, value);
			if (1 == shape)
				selected = CScalarProjectElement::PopConvert((*(*inner)[1])[0]->Pop())->Pcr();
		}
		CExpression *view = CDSLMatchView::PexprSingleColumnProject(mp, inner, selected);
		ok &= nullptr != view && (1 == shape ? view == inner : (*view)[0] == inner);
		CRefCount::SafeRelease(view);
		ok &= nullptr == CDSLMatchView::PexprSingleColumnProject(mp, inner, left);
		CExpression *any = PexprScalarAny(mp, fix, inner, left, selected);
		CExpression *source = fix.PexprLogicalSelect(outer, any);
		outer->Release();
		any->Release();
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		// An unrelated Project is not peeled to expose the Filter beneath it.
		ok &= matched == (2 != shape);
		if (matched)
		{
			CDSLConstraintChecker checker(mp);
			ok &= checker.FCheck(rule, model);
			CDSLInstantiator instantiator(mp);
			CExpression *target = instantiator.PexprInstantiate(rule, model);
			ok &= nullptr != target;
			if (nullptr != target)
			{
				ok &= (*source)[1]->Pop()->Matches((*target)[1]->Pop()) &&
					CScalarSubqueryAny::PopConvert((*target)[1]->Pop())->Pcr() == selected &&
					!source->Matches(target);
				target->Release();
			}
			// Removing the explicit SELECT must not silently expose the full
			// input schema as the IN result (or choose its first column).
			CDSLRule *drop = PruleParse(mp,
				"InSubFilter<a0>(Input<t0>,Proj<a1 s0>(Filter<p0 a2>(Input<t1>)))|"
				"InSubFilter<a3>(Input<t2>,Filter<p1 a4>(Input<t3>))|"
				"t2 := t0;t3 := t1;a3 := a0;a4 := a2;p1 := p0");
			GPOS_UNITTEST_ASSERT(nullptr != drop);
			CDSLModel *dropModel = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher dropMatcher(mp, drop);
			ok &= dropMatcher.FMatch(drop->PfragSrc()->PopRoot(), source, dropModel);
			CExpression *dropped = instantiator.PexprInstantiate(drop, dropModel);
			ok &= nullptr == dropped;
			CRefCount::SafeRelease(dropped);
			dropModel->Release();
			drop->Release();
		}
		model->Release();
		source->Release();
	}
	rule->Release();
	return ok ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_ExistentialInputDemand()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (ULONG shape = 0; shape < 6; shape++)
	{
		CColRefArray *cols = GPOS_NEW(mp) CColRefArray(mp);
		CColRef *col = fix.PcrCreateInt4("input");
		if (4 != shape)
			cols->Append(col);
		CExpression *input = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalConstTableGet(mp, cols, GPOS_NEW(mp) IDatum2dArray(mp)));
		input->AddRef();
		CExpression *project = CUtils::PexprAddProjection(mp, input,
			2 == shape ? fix.PexprGenerateSeries(col) : CUtils::PexprScalarConstInt4(mp, 42));
		if (1 == shape)
			project = CUtils::PexprAddProjection(mp, project, CUtils::PexprScalarConstInt4(mp, 43));
		if (3 == shape)
		{
			// The filter consumes a computed value: peeling through it is invalid.
			CColRef *computed = CScalarProjectElement::PopConvert((*(*project)[1])[0]->Pop())->Pcr();
			CExpression *predicate = fix.PexprPredAtom(computed);
			CExpression *filtered = fix.PexprLogicalSelect(project, predicate);
			predicate->Release();
			project->Release();
			project = filtered;
		}
		if (5 == shape)
			project = CUtils::PexprLimit(mp, project, 0, 0);
		CExpression *prepared = CUtils::PexprExistentialInput(mp, project);
		if (2 == shape || 3 == shape || 5 == shape)
			ok &= prepared == project;
		else if (4 == shape)
			ok &= COperator::EopLogicalProject == prepared->Pop()->Eopid() &&
				(*prepared)[0] == input && 1 == prepared->DeriveOutputColumns()->Size() &&
				CUtils::FScalarConstTrue((*(*(*prepared)[1])[0])[0]);
		else
			ok &= prepared == input;
		prepared->Release();
		if (0 == shape || 5 == shape)
		{
			for (BOOL negated : {false, true})
			{
				project->AddRef();
				COperator *op = negated
					? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
					: static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryExists(mp));
				CExpression *subquery = GPOS_NEW(mp) CExpression(mp, op, project);
				for (BOOL correlated : {false, true})
				{
					CExpression *outer = fix.PexprLogicalGet("existence_outer", 1);
					CExpression *rewritten = nullptr, *residual = nullptr;
					CSubqueryHandler handler(mp, correlated);
					ok &= handler.FProcess(outer, subquery, CSubqueryHandler::EsqctxtFilter,
						&rewritten, &residual);
					CExpression *expected = 0 == shape ? input : project;
					ok &= nullptr != rewritten && (negated
						? (*rewritten)[1] == expected : (*(*rewritten)[1])[0] == expected);
					CRefCount::SafeRelease(rewritten);
					CRefCount::SafeRelease(residual);
				}
				subquery->Release();
			}
		}
		project->Release();
		input->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PreApplyCorpusElimination()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CTableDescriptor *ptabdesc =
		fix.PtabdescCreate("insub_same", 2, 0 /*key*/, false /*nullable*/);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet(ptabdesc, "insub_outer", &pdrgpcrOuter);
	ptabdesc->AddRef();
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet(ptabdesc, "insub_inner", &pdrgpcrInner);
	// The live PostgreSQL->ORCA tree folds the rule's pass-through Proj away.
	// Keep a local reference while ScalarSubqueryAny owns the expression.
	pexprInnerGet->AddRef();
	CExpression *pexprAny = PexprScalarAny(
		mp, fix, pexprInnerGet, (*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	// A sibling predicate is deliberately present: eliminating the IN must not
	// eliminate the rest of the WHERE clause with it.
	CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
	pexprAny->AddRef();
	pdrgpexprConj->Append(pexprAny);
	pdrgpexprConj->Append(
		fix.PexprEqPred((*pdrgpcrOuter)[1], (*pdrgpcrOuter)[0]));
	CExpression *pexprWhere =
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj);
	CExpression *pexprSource = fix.PexprLogicalSelect(pexprOuter, pexprWhere);
	pexprOuter->Release();
	pexprAny->Release();
	pexprWhere->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_CORPUS_INSUB_ELIM_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				prule->EopidSrcRoot());
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(!checker.FCheck(prule, pmodel));
	pmodel->Release();
	// Preserve the residual test with genuinely equal (alias-renamed) inputs.
	CExpression *pexprInnerResidual = fix.PexprEqPred((*pdrgpcrInner)[1], (*pdrgpcrInner)[0]);
	CExpression *pexprFilteredInner = fix.PexprLogicalSelect(pexprInnerGet, pexprInnerResidual);
	pexprInnerResidual->Release();
	CExpressionArray *pdrgpexprEqualConj = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprEqualConj->Append(PexprScalarAny(mp, fix, pexprFilteredInner,
		(*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]));
	pdrgpexprEqualConj->Append(fix.PexprEqPred((*pdrgpcrOuter)[1], (*pdrgpcrOuter)[0]));
	CExpression *pexprEqualPred = CPredicateUtils::PexprConjunction(mp, pdrgpexprEqualConj);
	CExpression *pexprEqualInputs = fix.PexprLogicalSelect((*pexprSource)[0], pexprEqualPred);
	pexprEqualPred->Release();
	pexprSource->Release();
	pexprSource = pexprEqualInputs;
	pmodel = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel));
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));

	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopScalarCmp == (*pexprTarget)[1]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_RejectsDifferentTable()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("insub_outer_table", 2, &pdrgpcrOuter, 0);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("insub_inner_table", 2, &pdrgpcrInner, 0);
	CColRefArray *pdrgpcrProjected = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProjected->Append((*pdrgpcrInner)[0]);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprInnerGet, pdrgpcrProjected);
	pdrgpcrProjected->Release();
	CExpression *pexprAny = PexprScalarAny(
		mp, fix, pexprProject, (*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprSource = fix.PexprLogicalSelect(pexprOuter, pexprAny);
	pexprOuter->Release();
	pexprAny->Release();

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_CORPUS_INSUB_ELIM_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(!checker.FCheck(prule, pmodel));

	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PostApplyIdentity()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("insub_apply_outer", 2, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet("insub_apply_inner", 2, &pdrgpcrInner);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAny, pexprPred);

	CDSLRule *prule = PruleParse(mp, GPOPT_DSL_INSUB_IDENTITY_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopScalarSubqueryAny ==
				CLogicalApply::PopConvert(pexprTarget->Pop())
					->EopidOriginSubq());
	GPOS_UNITTEST_ASSERT(COperator::EopScalarCmp == (*pexprTarget)[2]->Pop()->Eopid());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLInSubTest::EresUnittest_PostApplyDistinctDrop()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("insub_distinct_outer", 2, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("insub_distinct_inner", 2, &pdrgpcrInner);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInner)[0]);
	CExpression *pexprDistinct =
		fix.PexprLogicalGbAgg(pexprInnerGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprOuter, pexprDistinct, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAny, pexprPred);

	CDSLRule *typed = PruleParse(mp, GPOPT_DSL_INSUB_DISTINCT_DROP_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != typed);
	CDSLConstraintChecker checker(mp);
	pexprOuter->AddRef();
	pexprDistinct->AddRef();
	pexprPred->AddRef();
	CExpression *semi = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalLeftSemiJoin(mp, CXform::ExfLeftSemiApplyIn2LeftSemiJoin),
		pexprOuter, pexprDistinct, pexprPred);
	for (CExpression *source : {pexprSource, semi})
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(!model->FDedupDrop());
		GPOS_UNITTEST_ASSERT(checker.FCheck(typed, model));
		CDSLInstantiator builder(mp);
		CExpression *target = builder.PexprInstantiate(typed, model);
		GPOS_UNITTEST_ASSERT(nullptr != target);
		if (source == semi)
		{
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiJoin == target->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT((*target)[2]->Matches(pexprPred));
			GPOS_UNITTEST_ASSERT((*target)[1] == pexprInnerGet);
			GPOS_UNITTEST_ASSERT(target->Pop()->Matches(semi->Pop()));
			GPOS_UNITTEST_ASSERT(CLogicalLeftSemiJoin::PopConvert(target->Pop())->OriginXform() ==
				CXform::ExfLeftSemiApplyIn2LeftSemiJoin);
		}
		else
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == target->Pop()->Eopid());
		target->Release();
		model->Release();
		// Without the SELECT, this target exposes two inner outputs instead
		// of the captured one. Neither carrier permits guessing a result column.
		CDSLRule *wide = PruleParse(mp,
			"InSubFilter<a0>(Input<t0>,Proj*<a1 s0>(Input<t1>))|"
			"InSubFilter<a2>(Input<t2>,Input<t3>)|t2 := t0;t3 := t1;a2 := a0");
		CDSLModel *wideModel = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, wide).FMatch(wide->PfragSrc()->PopRoot(), source, wideModel));
		CExpression *wideTarget = builder.PexprInstantiate(wide, wideModel);
		GPOS_UNITTEST_ASSERT(nullptr == wideTarget);
		wideModel->Release();
		wide->Release();
	}
	semi->Release();
	typed->Release();

	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

// EOF
