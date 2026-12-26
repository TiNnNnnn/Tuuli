//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLProjTest.cpp
//
//	@doc:
//		Implementation of the Proj three-stage tests (see header). Builds a live
//		CLogicalProject via the fixture, drives match -> instantiate, and asserts
//		binding / output-column invariant / operator-identity gating.
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLProjTest.h"

#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/xforms/CXformCollapseGbAgg.h"
#include "gpopt/xforms/CXformSimplifyGbAgg.h"
#include "gpopt/xforms/CXformSplitGbAgg.h"

#include "gpos/base.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CColumnFactory.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLPlanTemplate.h"
#include "gpopt/dsl/CDSLRewriteProgram.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/dsl/CDSLRulePrefixIndex.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalGbAggDeduplicate.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalLeftOuterApply.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarCast.h"
#include "gpopt/operators/CScalarFunc.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarCoerceViaIO.h"
#include "gpopt/translate/CTranslatorDXLToExpr.h"
#include "gpopt/translate/CTranslatorExprToDXL.h"
#include "naucrates/dxl/CDXLUtils.h"
#include "naucrates/dxl/operators/CDXLNode.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarIf.h"
#include "gpopt/operators/CScalarNullTest.h"
#include "gpopt/operators/CScalarNullIf.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "naucrates/md/IMDTypeBool.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

// identity Proj rule: target reuses source's table / attrs / schema bindings.
#define GPOPT_DSL_PROJ_IDENTITY_RULE                            \
	"Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|"            \
	"TableEq(t1,t0);AttrsEq(a1,a0);SchemaEq(s1,s0)"

#define GPOPT_DSL_PROJ_DEDUP_CHAIN_RULE                                  \
	"Proj<a1 s1>(Proj*<a0 s0>(Input<t0>))|"                              \
	"Proj*<a2 s2>(Input<t1>)|"                                           \
	"AttrsEq(a0,a1);AttrsSub(a0,t0);AttrsSub(a1,s0);"                    \
	"TableEq(t1,t0);AttrsEq(a2,a0);SchemaEq(s2,s1)"

#define GPOPT_DSL_PROJ_REBIND_RULE                                      \
	"Proj<a2 s0>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|"               \
	"Proj<a5 s1>(InnerJoin<a3 a4>(Input<t2>,Input<t3>))|"               \
	"AttrsEq(a0,a2);AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a2,t0);"   \
	"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a3,a0);AttrsEq(a4,a1);"      \
	"AttrsEq(a5,a1);SchemaEq(s1,s0)"

#define GPOPT_DSL_ROOT_DEDUP_DROP_RULE                                  \
	"Proj*<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|"                    \
	"AttrsSub(a0,t0);Unique(t0,a0);TableEq(t1,t0);AttrsEq(a1,a0);"       \
	"SchemaEq(s1,s0)"

#define GPOPT_DSL_COLLAPSE_DEDUP_RULE                                  \
	"Proj*<a1 s1>(Proj*<a0 s0>(Input<t0>))|"                            \
	"Proj*<a2 s2>(Input<t1>)|"                                         \
	"AttrsSub(a1,s0);t1 := t0;a2 := a1;s2 := s1"

#define GPOPT_DSL_COLLAPSE_IDENTITY_PROJECT_RULE                        \
	"Proj<a0 s0>(Proj<a1 s1>(Input<t0>))|"                              \
	"Proj<a2 s2>(Input<t1>)|"                                           \
	"TableEq(t1,t0);AttrsEq(a0,a1);AttrsEq(a2,a1);"                     \
	"AttrsSub(a0,s1);AttrsSub(a1,t0);SchemaEq(s2,s0);"                  \
	"ErrorFree(a1);Deterministic(a1)"

#define GPOPT_DSL_COMPUTE_IDENTITY_RULE                                  \
	"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"          \
	"TableEq(t1,t0);ExprListEq(e1,e0);AttrsEq(a1,a0);SchemaEq(s1,s0);"    \
	"ErrorFree(e0);Deterministic(e0)"

#define GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_SUBQUERY_RULE                  \
	"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Bind<n2 a3>(Input<t1>))|" \
	"OutputAttrs(a4,t0);DepsDisjoint(e0,a2);DepsDisjoint(a4,a2);"              \
	"t1 := t0;s1 := s0;Context(n0) := e0;Subquery(a2,t2) := n0;"            \
	"n2 := n0;a3 := a2;n1 := Column(a2);e1 := Context(e0,n1);a1 := ScalarDeps(e1)"

#define GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_SUBQUERY_CHAIN_RULE           \
	"Compute<e0 a0 s0>(Input<t0>)|"                                       \
	"Compute<e2 a1 s1>(Bind<n5 a6>(Bind<n2 a3>(Input<t1>)))|"              \
	"OutputAttrs(a4,t0);DepsDisjoint(e0,a2);DepsDisjoint(a4,a2);"            \
	"DepsDisjoint(e0,a6);DepsDisjoint(a4,a6);DepsDisjoint(a2,a6);"           \
	"t1 := t0;s1 := s0;Item(n0,a7,e3) := e0;Subquery(a2,t2) := n0;"       \
	"Context(n3) := e3;BoolValue(p0) := n3;Exists(t3) := p0;"               \
	"n2 := n0;a3 := a2;n5 := n3;n1 := Column(a2);n4 := Column(a6);"       \
	"e4 := Context(e3,n4);e2 := Item(n1,a7,e4);a1 := ScalarDeps(e2)"

#define GPOPT_DSL_COLLAPSE_INDEPENDENT_COMPUTE_RULE                       \
	"Compute<e0 a0 s0>(Compute<e1 a1 s1>(Input<t0>))|"                    \
	"Compute<e2 a2 s2>(Input<t1>)|TableEq(t1,t0);"                        \
	"DepsDisjoint(e0,s1);ExprConcat(e2,e0,e1)"

#define GPOPT_DSL_SPLIT_COMPUTE_RULE                                      \
	"Compute<e0 a0 s0>(Compute<e1 a1 s1>(Input<t0>))|"                    \
	"Compute<e3 a3 s3>(Compute<e2 a2 s2>(Input<t1>))|"                    \
	"TableEq(t1,t0);ExprSplit(e2,e3,e0,e1)"

#define GPOPT_DSL_COMPUTE_FILTER_COMMUTE_RULE                              \
	"Compute<e0 a0 s0>(Filter<p0 a1 a2>(Input<t0>))|"                      \
	"Filter<p0 a1 a2>(Compute<e0 a0 s0>(Input<t0>))|"                       \
	"DepsDisjoint(p0,s0);ErrorFree(e0);Deterministic(e0)"

#define GPOPT_DSL_TYPED_NULL_COMPUTE_RULE                                  \
	"Proj<a0 s0>(Input<t0>)|Compute<e0 a1 s1>(Input<t0>)|"                 \
	"e0 := ExprNulls(a0);OutputAttrs(a2,e0);AttrsEmpty(a1);SchemaFromAttrs(s1,a2)"

static CDSLRule *
PdslruleParseLocal(CMemoryPool *mp, const CHAR *sz_dsl)
{
	CWStringDynamic strErr(mp);
	CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, sz_dsl, "EQ" /*verdict*/, &strErr);
	if (nullptr == rule) GPOS_TRACE(strErr.GetBuffer());
	return rule;
}

// build Project(Get t0[ulCols], projlist over the first ulProj output columns).
static void
BuildProjectOverGet(CDSLTestFixture &fix, ULONG ulCols, ULONG ulProj,
					CExpression **ppGet, CExpression **ppProject,
					CColRefArray **ppdrgpcrOut)
{
	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", ulCols, &pdrgpcrOut);

	GPOS_UNITTEST_ASSERT(ulProj <= ulCols);
	CColRefArray *pdrgpcrProj = GPOS_NEW(fix.Pmp()) CColRefArray(fix.Pmp());
	for (ULONG ul = 0; ul < ulProj; ul++)
	{
		pdrgpcrProj->Append((*pdrgpcrOut)[ul]);
	}
	CExpression *pexprProject = fix.PexprLogicalProject(pexprGet, pdrgpcrProj);
	pdrgpcrProj->Release();

	*ppGet = pexprGet;
	*ppProject = pexprProject;
	*ppdrgpcrOut = pdrgpcrOut;
}

static CExpression *
PexprProjectWithScalar(CMemoryPool *mp, CExpression *pexprChild,
					   CColRef *pcrOutput, CExpression *pexprScalar)
{
	CExpressionArray *pdrgpexprElems = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprElems->Append(GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectElement(mp, pcrOutput), pexprScalar));
	CExpression *pexprList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprElems);
	pexprChild->AddRef();
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), pexprChild, pexprList);
}

static GPOS_RESULT
EresProjectColumnOrder()
{
	CAutoMemoryPool amp;
	auto *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *columns = nullptr;
	auto *input = fix.PexprLogicalGet("project_order", 2, &columns);
	auto *items = GPOS_NEW(mp) CExpressionArray(mp);
	CColRef *outputs[] = {fix.PcrCreateInt4("x"), fix.PcrCreateInt4("y"), fix.PcrCreateInt4("z")};
	for (ULONG i = 0; i < 3; ++i)
		items->Append(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectElement(mp, outputs[i]),
			CUtils::PexprScalarIdent(mp, (*columns)[1 - i % 2])));
	CAutoRef<CExpression> project(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp),
		input, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items)));

	for (const char *text : {GPOPT_DSL_PROJ_IDENTITY_RULE, GPOPT_DSL_COMPUTE_IDENTITY_RULE,
		"Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|t1 := t0;a1 := a0;s1 := s0"})
	{
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text));
		GPOS_UNITTEST_ASSERT(rule.Value());
		const auto *root = rule->PfragSrc()->PopRoot();
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(root, project.Value(), model.Value()));
		const auto offset = EdslopCompute == root->Edslop() ? 1 : 0;
		const auto *used = model->PdrgpcrAttrs((*root->Pdrgpsym())[offset]);
		const auto *schema = model->PdrgpcrSchema((*root->Pdrgpsym())[offset + 1]);
		GPOS_UNITTEST_ASSERT(used && 2 == used->Size() &&
			(*used)[0] == (*columns)[1] && (*used)[1] == (*columns)[0]);
		GPOS_UNITTEST_ASSERT(schema && 3 == schema->Size());
		for (ULONG i = 0; i < 3; ++i) GPOS_UNITTEST_ASSERT((*schema)[i] == outputs[i]);
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresFilterContextUsesProjectedColumn()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Filter<p0 a0>(Compute<e0 a1 s0>(Input<t0>))|"
		"Compute<e1 a4 s1>(Filter<p1 a5>(Input<t1>))|"
		"Item(n0,a2,e2) := e0;Item() := e2;Column(a1) := n0;"
		"Context(n1) := p0;Column(a2) := n1;t1 := t0;e1 := e0;a4 := a1;"
		"s1 := s0;p1 := Context(p0,n0);a5 := ScalarDeps(p1);AttrsSub(a5,t0);"
		"OutputAttrs(a6,t0);DepsDisjoint(a6,a2)");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("filter_context", 1, &columns);
	CColRef *original = (*columns)[0];
	CColRef *alias = fix.PcrCreateInt4("alias");
	CExpression *project = PexprProjectWithScalar(mp, input, alias,
		CUtils::PexprScalarIdent(mp, original));
	auto predicate_for = [&](CColRef *left, CColRef *right) {
		return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp)
			CScalarBoolOp(mp, CScalarBoolOp::EboolopOr),
			fix.PexprEqConst(left, 1), fix.PexprEqConst(right, 2));
	};
	GPOS_RESULT result = GPOS_OK;
	for (CColRef *first : {original, alias})
		for (CColRef *second : {original, alias})
		{
			CExpression *predicate = predicate_for(first, second);
			CExpression *source = fix.PexprLogicalSelect(project, predicate);
			CDSLModel *model = nullptr;
			const BOOL matched = CDSLMatcher(mp, rule).FMatchSource(source, &model);
			const BOOL accepted = matched && CDSLConstraintChecker(mp).FCheck(rule, model);
			if (matched != (first == alias || second == alias) ||
				accepted != ((first == alias) != (second == alias)))
				result = GPOS_FAILED;
			if (accepted)
			{
				CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
				CExpression *expected = predicate_for(original, original);
				if (nullptr == target || !(*(*target)[0])[1]->Matches(expected))
					result = GPOS_FAILED;
				expected->Release();
				CRefCount::SafeRelease(target);
			}
			model->Release();
			source->Release();
			predicate->Release();
		}
	project->Release();
	input->Release();
	rule->Release();
	return result;
}

static GPOS_RESULT
EresScalarSubqueryCorrelationScope()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *left_cols = nullptr;
	CColRefArray *right_cols = nullptr;
	CExpression *left = fix.PexprLogicalGet("scope_left", 1, &left_cols);
	CExpression *right = fix.PexprLogicalGet("scope_right", 1, &right_cols);
	CColRef *enclosing = fix.PcrCreateInt4("enclosing_parameter");
	for (ULONG scope = 0; scope < 4; ++scope)
	{
		CExpressionArray *predicates = GPOS_NEW(mp) CExpressionArray(mp);
		if (scope & 1) predicates->Append(fix.PexprPredAtom((*left_cols)[0]));
		if (scope & 2) predicates->Append(fix.PexprPredAtom(enclosing));
		CExpression *predicate = CPredicateUtils::PexprConjunction(mp, predicates);
		CExpression *inner = nullptr;
		if (0 == scope)
		{
			right->AddRef();
			inner = right;
		}
		else
		{
			inner = fix.PexprLogicalSelect(right, predicate);
		}
		predicate->Release();
		CExpression *source = PexprProjectWithScalar(
			mp, left, fix.PcrCreateInt4("scope_value"), GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CScalarSubquery(mp, (*right_cols)[0], false, false),
				inner));
		for (BOOL wrong_result : {false, true})
		{
			std::string text = "Compute<e0 a0 s0>(Input<t0>)|"
				"Compute<e1 a1 s1>(Bind<n2 a3>(Input<t1>))|"
				"t1 := t0;s1 := s0;Context(n0) := e0;Subquery(a2,t2) := n0;"
				"n2 := n0;n1 := Column(a2);e1 := Context(e0,n1);a1 := ScalarDeps(e1);";
			text += wrong_result ? "a3 := a0" : "a3 := a2";
			CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
			GPOS_UNITTEST_ASSERT(nullptr != rule);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatch(
				rule->PfragSrc()->PopRoot(), source, model));
			GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model));
			CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
			GPOS_UNITTEST_ASSERT((nullptr == target) == wrong_result);
			if (nullptr != target)
			{
				GPOS_UNITTEST_ASSERT(target->DeriveOuterReferences()->Equals(
					source->DeriveOuterReferences()));
				GPOS_UNITTEST_ASSERT((*(*target)[0])[1] == inner);
			}
			CRefCount::SafeRelease(target);
			model->Release();
			rule->Release();
		}
		source->Release();
	}
	left->Release();
	right->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresScalarSubqueryDemand()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_SUBQUERY_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	CExpression *left = fix.PexprLogicalGet("demand_left", 1);
	for (BOOL fallible : {false, true})
	{
		CExpression *bounded = CUtils::PexprLogicalCTGDummy(mp);
		CExpression *value = CUtils::PexprScalarConstInt4(mp, 1);
		if (fallible)
			value = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarCoerceViaIO(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4),
				-1, COperator::EcfExplicitCast, -1), value);
		CColRef *selected = fix.PcrCreateInt4("demand_value");
		CExpression *inner = PexprProjectWithScalar(mp, bounded, selected, value);
		bounded->Release();
		GPOS_UNITTEST_ASSERT(1 >= inner->DeriveMaxCard().Ull());
		CExpression *source = PexprProjectWithScalar(mp, left,
			fix.PcrCreateInt4("demand_result"), GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubquery(mp, selected, false, false), inner));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model));
		CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
		GPOS_UNITTEST_ASSERT(nullptr != target);
		CExpression *apply = (*target)[0];
		GPOS_UNITTEST_ASSERT(apply->Pop()->Eopid() == (fallible
			? COperator::EopLogicalLeftOuterCorrelatedApply : COperator::EopLogicalLeftOuterApply));
		GPOS_UNITTEST_ASSERT((*apply)[1] == inner);
		GPOS_UNITTEST_ASSERT(CLogicalApply::PopConvert(apply->Pop())->EopidOriginSubq() ==
			COperator::EopScalarSubquery);
		target->Release(); model->Release(); source->Release();
	}
	left->Release(); rule->Release();
	return GPOS_OK;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresProjectColumnOrder),
		GPOS_UNITTEST_FUNC(EresFilterContextUsesProjectedColumn),
		GPOS_UNITTEST_FUNC(EresScalarSubqueryCorrelationScope),
		GPOS_UNITTEST_FUNC(EresScalarSubqueryDemand),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_MatchBindsProjectedColumns),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_InstantiatePreservesOutput),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_InstantiateRebindsTargetAttrs),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_InstantiateRebindsDistinctKeys),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_JoinKeyBindingIsComplete),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_PreservesHiddenLimitShell),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_TrivialSelectContinuesDedupChain),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_DroppedDedupFeedsParentProject),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_NestedProjStarConsumesGeneratedDedup),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_CollapseGbAggRuleBoundaries),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_CollapseIdentityProject),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_ComputeExactRoundTrip),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_TypedProjectResultTypes),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_TypedVirtualIdentityProject),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_TypedScalarPhases),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_ExpressionDefinedScalarSubquery),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_ExpressionDefinedSubqueryChain),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_ComputeFilterCommutesWithCorrelatedPredicate),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_ComputeConditionalSafety),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_ComputeCastSafety),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_IOCoercePropertiesRoundTrip),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_CollapseIndependentCompute),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_SplitPartiallyIndependentCompute),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_SourceListDecomposition),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_ComputeSrfNativeDifferential),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_ComputeRecursiveRewrite),
		GPOS_UNITTEST_FUNC(
			CDSLProjTest::EresUnittest_ConstructTypedNullExpressions),
		GPOS_UNITTEST_FUNC(CDSLProjTest::EresUnittest_NoFireOnWrongRoot),
	};

	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ExpressionDefinedScalarSubquery()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_SUBQUERY_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("project_scalar_outer", 1, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInner =
		fix.PexprLogicalGet("project_scalar_inner", 1, &pdrgpcrInner);
	CExpression *pexprSubquery = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubquery(
			mp, (*pdrgpcrInner)[0], false, false),
		pexprInner);
	CColRef *pcrOutput = fix.PcrCreateInt4("project_scalar_value");
	CExpression *pexprSource = PexprProjectWithScalar(
		mp, pexprOuter, pcrOutput, pexprSubquery);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	const BOOL fMatched = matcher.FMatch(
		prule->PfragSrc()->PopRoot(), pexprSource, pmodel);
	const BOOL fChecked = fMatched && checker.FCheck(prule, pmodel);
	if (!fChecked)
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		CExpression *pexprApply = nullptr == pexprTarget
			? nullptr
			: (*pexprTarget)[0];
		if (nullptr == pexprApply ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			COperator::EopLogicalLeftOuterCorrelatedApply != pexprApply->Pop()->Eopid() ||
			pexprInner != (*pexprApply)[1] ||
			COperator::EopScalarSubquery !=
				CLogicalApply::PopConvert(pexprApply->Pop())->EopidOriginSubq() ||
			(*pexprTarget)[1]->DeriveHasSubquery() ||
			!pexprTarget->DeriveOutputColumns()->ContainsAll(
				pexprSource->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	// Extraction replaces a subquery with an Apply output. Its dependencies
	// must be derived from the new list, never copied from the old expression.
	for (BOOL stale : {false, true})
	{
		std::string text = "Compute<e0 a0 s0>(Input<t0>)|"
			"Compute<e1 a1 s1>(Bind<n2 a3>(Input<t1>))|"
			"t1 := t0;s1 := s0;Context(n0) := e0;Subquery(a2,t2) := n0;"
			"n2 := n0;a3 := a2;n1 := Column(a2);e1 := Context(e0,n1);";
		text += stale ? "a1 := a0" : "a1 := ScalarDeps(e1)";
		CDSLRule *typed = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != typed);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(
			typed->PfragSrc()->PopRoot(), pexprSource, model));
		GPOS_UNITTEST_ASSERT(checker.FCheck(typed, model));
		CDSLInstantiator builder(mp);
		CExpression *target = builder.PexprInstantiate(typed, model);
		GPOS_UNITTEST_ASSERT((nullptr == target) == stale);
		if (nullptr != target)
		{
			GPOS_UNITTEST_ASSERT(!(*target)[1]->DeriveHasSubquery());
			GPOS_UNITTEST_ASSERT((*target)[0]->DeriveOutputColumns()->ContainsAll(
				(*target)[1]->DeriveUsedColumns()));
			GPOS_UNITTEST_ASSERT(target->DeriveOutputColumns()->ContainsAll(
				pexprSource->DeriveOutputColumns()));
		}
		CRefCount::SafeRelease(target);
		model->Release();
		typed->Release();
	}
	pexprSubquery->AddRef();
	CExpression *predicate = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarNullTest(mp), pexprSubquery);
	CExpression *filtered = fix.PexprLogicalSelect(pexprOuter, predicate);
	for (BOOL stale : {false, true})
	{
		std::string text = "Filter<p0 a0>(Input<t0>)|"
			"Filter<p1 a1>(Bind<n3 a3>(Input<t1>))|"
			"t1 := t0;Context(n0) := p0;Subquery(a2,t2) := n0;"
			"n3 := n0;a3 := a2;n1 := Column(a2);p1 := Context(p0,n1);";
		text += stale ? "a1 := a0" : "n2 := BoolValue(p1);a1 := ScalarDeps(n2)";
		CDSLRule *typed = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != typed);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(
			typed->PfragSrc()->PopRoot(), filtered, model));
		GPOS_UNITTEST_ASSERT(checker.FCheck(typed, model));
		CDSLInstantiator builder(mp);
		CExpression *target = builder.PexprInstantiate(typed, model);
		GPOS_UNITTEST_ASSERT((nullptr == target) == stale);
		if (nullptr != target)
		{
			GPOS_UNITTEST_ASSERT(!(*target)[1]->DeriveHasSubquery());
			GPOS_UNITTEST_ASSERT((*target)[0]->DeriveOutputColumns()->ContainsAll(
				(*target)[1]->DeriveUsedColumns()));
		}
		CRefCount::SafeRelease(target);
		model->Release();
		typed->Release();
	}
	filtered->Release();
	predicate->Release();
	pmodel->Release();
	pexprSource->Release();
	pexprOuter->Release();

	CColRefArray *pdrgpcrGenerated = nullptr;
	CExpression *pexprGeneratedOuter =
		fix.PexprLogicalGet("project_generated_outer", 1);
	CExpression *pexprGeneratedInner = fix.PexprLogicalGet(
		"project_generated_inner", 1, &pdrgpcrGenerated);
	CExpression *pexprGeneratedSource = PexprProjectWithScalar(
		mp, pexprGeneratedOuter, fix.PcrCreateInt4("generated_value"),
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarSubquery(
				mp, (*pdrgpcrGenerated)[0], false, true),
			pexprGeneratedInner));
	CDSLModel *pmodelGenerated = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherGenerated(mp, prule);
	GPOS_UNITTEST_ASSERT(!matcherGenerated.FMatch(
		prule->PfragSrc()->PopRoot(), pexprGeneratedSource, pmodelGenerated));
	pmodelGenerated->Release();
	pexprGeneratedSource->Release();
	pexprGeneratedOuter->Release();

	CColRefArray *pdrgpcrReturnedOuter = nullptr;
	CExpression *pexprReturnedOuter = fix.PexprLogicalGet(
		"project_returned_outer", 1, &pdrgpcrReturnedOuter);
	CExpression *pexprReturnedInner =
		fix.PexprLogicalGet("project_returned_inner", 1);
	CExpression *pexprReturnedSource = PexprProjectWithScalar(
		mp, pexprReturnedOuter, fix.PcrCreateInt4("returned_value"),
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarSubquery(
					mp, (*pdrgpcrReturnedOuter)[0], false, false),
			pexprReturnedInner));
	CDSLModel *pmodelReturned = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherReturned(mp, prule);
	GPOS_UNITTEST_ASSERT(!matcherReturned.FMatch(
		prule->PfragSrc()->PopRoot(), pexprReturnedSource, pmodelReturned));
	pmodelReturned->Release();
	pexprReturnedSource->Release();
	pexprReturnedOuter->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ExpressionDefinedSubqueryChain()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_SUBQUERY_CHAIN_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CExpression *pexprOuter = fix.PexprLogicalGet("project_chain_outer", 1);
	CColRefArray *pdrgpcrScalar = nullptr;
	CExpression *pexprScalarInner =
		fix.PexprLogicalGet("project_chain_scalar", 1, &pdrgpcrScalar);
	CExpression *pexprExistsInner =
		fix.PexprLogicalGet("project_chain_exists", 1);
	CExpression *existsBase = pexprExistsInner;
	for (ULONG i = 0; i < 2; ++i)
	{
		CExpression *project = PexprProjectWithScalar(mp, pexprExistsInner,
			fix.PcrCreateInt4("unused_exists_value"), CUtils::PexprScalarConstInt4(mp, 1));
		pexprExistsInner->Release();
		pexprExistsInner = project;
	}
	GPOS_UNITTEST_ASSERT(existsBase == CDSLExprListUtils::PexprExistentialInput(pexprExistsInner));
	// LIMIT and row-expanding projections are not transparent SELECT shells.
	pexprExistsInner->AddRef();
	CExpression *limit = CUtils::PexprLimit(mp, pexprExistsInner, 0, 1);
	GPOS_UNITTEST_ASSERT(limit == CDSLExprListUtils::PexprExistentialInput(limit));
	limit->Release();
	CExpression *srf = PexprProjectWithScalar(mp, pexprExistsInner,
		fix.PcrCreateInt4("exists_srf"),
		fix.PexprGenerateSeries(existsBase->DeriveOutputColumns()->PcrFirst()));
	GPOS_UNITTEST_ASSERT(srf == CDSLExprListUtils::PexprExistentialInput(srf));
	srf->Release();
	CExpressionArray *pdrgpexprElems = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprElems->Append(GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectElement(
			mp, fix.PcrCreateInt4("project_chain_scalar_value")),
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarSubquery(
				mp, (*pdrgpcrScalar)[0], false, false),
			pexprScalarInner)));
	pdrgpexprElems->Append(GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectElement(
			mp, COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
				fix.Pmda()->PtMDType<IMDTypeBool>(), default_type_modifier)),
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), pexprExistsInner)));
	pdrgpexprElems->Append(CUtils::PexprScalarProjectElement(mp,
		fix.PcrCreateInt4("project_chain_retained_value"),
		CUtils::PexprScalarIdent(mp, pexprOuter->DeriveOutputColumns()->PcrFirst())));
	CExpression *pexprSource = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), pexprOuter,
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprElems));

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		CExpression *pexprOuterApply = nullptr == pexprTarget
			? nullptr
			: (*pexprTarget)[0];
		if (nullptr == pexprOuterApply ||
			COperator::EopLogicalLeftOuterCorrelatedApply !=
				pexprOuterApply->Pop()->Eopid() ||
			COperator::EopLogicalLeftOuterCorrelatedApply !=
				(*pexprOuterApply)[0]->Pop()->Eopid() ||
			pexprScalarInner != (*(*pexprOuterApply)[0])[1] ||
			(*pexprTarget)[1]->DeriveHasSubquery())
		{
			eres = GPOS_FAILED;
		}
		GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
		GPOS_UNITTEST_ASSERT(GPOS_OK == eres);
		GPOS_UNITTEST_ASSERT(3 == (*pexprTarget)[1]->Arity() &&
			(*(*pexprTarget)[1])[2]->Matches((*(*pexprSource)[1])[2]));
		// The later EXISTS must not project the earlier fallible scalar query.
		GPOS_UNITTEST_ASSERT((*(*pexprOuterApply)[1])[0]->Matches(existsBase));
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalProject == pexprExistsInner->Pop()->Eopid());
		// Replay the complete scalar -> existential lowering chain after target
		// construction, retaining the same checked result identity.
		GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
		CDSLInstantiator replay(mp);
		CExpression *replayed = replay.PexprInstantiate(prule, pmodel);
		GPOS_UNITTEST_ASSERT(nullptr != replayed);
		GPOS_UNITTEST_ASSERT(!(*replayed)[1]->DeriveHasSubquery());
		GPOS_UNITTEST_ASSERT((*replayed)[1]->DeriveUsedColumns()->Equals(
			(*pexprTarget)[1]->DeriveUsedColumns()));
		GPOS_UNITTEST_ASSERT(replayed->DeriveOutputColumns()->ContainsAll(
			pexprSource->DeriveOutputColumns()));
		GPOS_UNITTEST_ASSERT((*replayed)[0]->DeriveOutputColumns()->ContainsAll(
			(*replayed)[1]->DeriveUsedColumns()));
		CRefCount::SafeRelease(replayed);
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprSource->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_CollapseIdentityProject()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_COLLAPSE_IDENTITY_PROJECT_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrInput = nullptr;
	CExpression *pexprGet =
		fix.PexprLogicalGet("collapse_project", 1, &pdrgpcrInput);
	CColRef *pcrInner = fix.PcrCreateInt4("inner_alias");
	CColRef *pcrOuter = fix.PcrCreateInt4("outer_alias");
	CExpression *pexprInner = PexprProjectWithScalar(
		mp, pexprGet, pcrInner,
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrInput)[0])));
	CExpression *pexprOuter = PexprProjectWithScalar(
		mp, pexprInner, pcrOuter,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, pcrInner)));

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprOuter, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			COperator::EopLogicalGet != (*pexprTarget)[0]->Pop()->Eopid() ||
			1 != (*pexprTarget)[1]->Arity())
		{
			eres = GPOS_FAILED;
		}
		else
		{
			CExpression *pexprElem = (*(*pexprTarget)[1])[0];
			if (pcrOuter !=
					CScalarProjectElement::PopConvert(pexprElem->Pop())->Pcr() ||
				COperator::EopScalarIdent != (*pexprElem)[0]->Pop()->Eopid() ||
				(*pdrgpcrInput)[0] !=
					CScalarIdent::PopConvert((*pexprElem)[0]->Pop())->Pcr())
			{
				eres = GPOS_FAILED;
			}
		}
	}

	// ErrorFree admits structural boolean/null-test composition and ORCA's
	// explicitly recognized built-in equality operators.
	CDSLRule *pruleSafety = PdslruleParseLocal(
		mp, "Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|"
			"TableEq(t1,t0);AttrsEq(a1,a0);SchemaEq(s1,s0);"
			"ErrorFree(a0);Deterministic(a0)");
	CColRef *pcrUnsafe = fix.PcrCreateInt4("unsafe_expr");
	CExpression *pexprUnsafe = PexprProjectWithScalar(
		mp, pexprGet, pcrUnsafe,
		fix.PexprEqPred((*pdrgpcrInput)[0], (*pdrgpcrInput)[0]));
	CDSLModel *pmodelUnsafe = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherUnsafe(mp, pruleSafety);
	if (!matcherUnsafe.FMatch(pruleSafety->PfragSrc()->PopRoot(),
							  pexprUnsafe, pmodelUnsafe) ||
		!checker.FCheck(pruleSafety, pmodelUnsafe))
	{
		eres = GPOS_FAILED;
	}

	pmodelUnsafe->Release();
	pexprUnsafe->Release();
	pruleSafety->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprOuter->Release();
	pexprInner->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ComputeExactRoundTrip()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_COMPUTE_IDENTITY_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrInput = nullptr;
	CExpression *pexprGet =
		fix.PexprLogicalGet("compute", 2, &pdrgpcrInput);
	CColRef *pcrDefined = fix.PcrCreateInt4("computed");
	CExpression *pexprProject = PexprProjectWithScalar(
		mp, pexprGet, pcrDefined,
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrInput)[0])));

	const CDSLOp *popSource = prule->PfragSrc()->PopRoot();
	CDSLSymbolArray *pdrgpsym = popSource->Pdrgpsym();
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(popSource, pexprProject, pmodel) ||
		!checker.FCheck(prule, pmodel) ||
		pmodel->PexprExpr((*pdrgpsym)[0]) != (*pexprProject)[1] ||
		1 != pmodel->PdrgpcrAttrs((*pdrgpsym)[1])->Size() ||
		(*pdrgpcrInput)[0] !=
			(*pmodel->PdrgpcrAttrs((*pdrgpsym)[1]))[0] ||
		1 != pmodel->PdrgpcrSchema((*pdrgpsym)[2])->Size() ||
		pcrDefined != (*pmodel->PdrgpcrSchema((*pdrgpsym)[2]))[0])
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			(*pexprTarget)[0] != pexprGet ||
			!(*pexprTarget)[1]->Matches((*pexprProject)[1]) ||
			!pexprTarget->DeriveOutputColumns()->Equals(
				pexprProject->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	// Column requires one attribute. An explicitly declared footprint must
	// resolve even when the target's SELECT list already has known dependencies.
	for (BOOL use_input_row : {false, true})
	{
		std::string text = "Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
			"t1 := t0;e1 := e0;s1 := s0;a1 := ScalarDeps(n0);";
		text += use_input_row ? "OutputAttrs(a2,t0);n0 := Column(a2)" : "n0 := Column(a0)";
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(
			rule->PfragSrc()->PopRoot(), pexprProject, model.Value()));
		GPOS_UNITTEST_ASSERT(checker.FCheck(rule.Value(), model.Value()));
		CDSLInstantiator inst(mp);
		CAutoRef<CExpression> target(inst.PexprInstantiate(rule.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT((nullptr == target.Value()) == use_input_row);
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprProject->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_TypedScalarPhases()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	const CHAR *rules[] = {
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
		"t1 := t0;e1 := e0;a1 := a0;s1 := s0",
		"Proj<a0 s0 e0>(Input<t0>)|Proj<a1 s1 e1>(Input<t1>)|"
		"t1 := t0;e1 := e0;a1 := a0;s1 := s0",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"t1 := t0;p1 := p0;a1 := a0",
		"Proj<a0 s0 Item(n0,a2,Item())>(Input<t0>)|"
		"Proj<a1 s1 Item(n1,a2,Item())>(Input<t1>)|"
		"t1 := t0;n1 := n0;a1 := a0;s1 := s0",
		"Filter<Compare(c0,v0) a0>(Input<t0>)|"
		"Filter<Compare(c0,v0) a1>(Input<t1>)|t1 := t0;a1 := a0",
		"Filter<Compare(c0,Args(n0,v0)) a0>(Input<t0>)|"
		"Filter<Compare(c0,Args(n0,v0)) a1>(Input<t1>)|t1 := t0;a1 := a0"};
	GPOS_RESULT result = GPOS_OK;
	for (ULONG op = 0; op < GPOS_ARRAY_SIZE(rules); ++op)
	{
		CDSLRule *rule = PdslruleParseLocal(mp, rules[op]);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		// Row scalars exclude direct aggregates/SRFs. A subquery starts a new
		// phase: neither an aggregate nor an SRF inside it invalidates the outer
		// expression. These are admission probes, not replacement rules.
		for (ULONG phase = 0; phase < 5; ++phase)
		{
			CColRefArray *columns = nullptr;
			CExpression *input = fix.PexprLogicalGet("phase_input", 1, &columns);
			CColRef *output = fix.PcrCreateInt4("phase_output");
			CExpression *value = nullptr;
			if (0 == phase)
				value = CUtils::PexprScalarConstInt4(mp, 1);
			else if (1 == phase)
				value = CUtils::PexprAgg(mp, fix.Pmda(), IMDType::EaggMax,
					(*columns)[0], false, false);
			else if (2 == phase)
				value = fix.PexprGenerateSeries((*columns)[0]);
			else
			{
				CColRefArray *inner_columns = nullptr;
				CExpression *inner = fix.PexprLogicalGet("phase_subquery", 1, &inner_columns);
				CColRef *selected = fix.PcrCreateInt4("phase_selected");
				CColRefArray *grouping = GPOS_NEW(mp) CColRefArray(mp);
				CExpression *nested = 3 == phase
					? fix.PexprLogicalGbAgg(inner, grouping, selected, (*inner_columns)[0])
					: PexprProjectWithScalar(mp, inner, selected,
						fix.PexprGenerateSeries((*inner_columns)[0]));
				grouping->Release();
				inner->Release();
				value = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, selected, false, false), nested);
			}
			CExpression *source = nullptr;
			if (2 == op || op >= 4)
			{
				CExpression *predicate = nullptr;
				if (2 == op)
					predicate = GPOS_NEW(mp) CExpression(
						mp, GPOS_NEW(mp) CScalarNullTest(mp), value);
				else
				{
					IMDId *comparison = (*columns)[0]->RetrieveType()->GetMdidForCmpType(IMDType::EcmptEq);
					comparison->AddRef();
					predicate = CUtils::PexprScalarCmp(mp, value,
						CUtils::PexprScalarConstInt4(mp, 1), comparison);
				}
				source = fix.PexprLogicalSelect(input, predicate);
				predicate->Release();
			}
			else
				source = PexprProjectWithScalar(mp, input, output, value);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher matcher(mp, rule);
			// Call/Compare retains its existing immutable-call restriction,
			// including SRFs nested in arguments; opaque values do not add it.
			const BOOL admitted = (0 == phase || phase >= 3) && !(op >= 4 && 4 == phase);
			const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
			if (admitted != matched)
			{
				GPOS_TRACE_FORMAT("Scalar phase op=%lu phase=%lu: expected %d, got %d",
					op, phase, admitted, matched);
				result = GPOS_FAILED;
			}
			if (matched)
			{
				CDSLConstraintChecker checker(mp);
				CDSLInstantiator instantiator(mp);
				CExpression *target = instantiator.PexprInstantiate(rule, model);
				if (!checker.FCheck(rule, model) || nullptr == target ||
					!target->Matches(source) ||
					!target->DeriveOutputColumns()->Equals(source->DeriveOutputColumns()))
					result = GPOS_FAILED;
				CRefCount::SafeRelease(target);
			}
			if (op < 2 && admitted)
			{
				const std::string guarded_text = std::string(rules[op]) + ";ErrorFree(e0)";
				CDSLRule *guarded = PdslruleParseLocal(mp, guarded_text.c_str());
				GPOS_UNITTEST_ASSERT(nullptr != guarded);
				CDSLModel *captured = GPOS_NEW(mp) CDSLModel(mp);
				CDSLConstraintChecker checker(mp);
				if (!CDSLMatcher(mp, guarded).FMatch(guarded->PfragSrc()->PopRoot(), source, captured) ||
					checker.FCheck(guarded, captured) != (0 == phase || 3 == phase))
					result = GPOS_FAILED;
				captured->Release();
				guarded->Release();
			}
			model->Release();
			source->Release();
			input->Release();
		}
		rule->Release();
	}
	return result;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_TypedProjectResultTypes()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	const CHAR *rules[] = {
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
		"t1 := t0;e1 := e0;a1 := a0;s1 := s0",
		"Proj<a0 s0 e0>(Input<t0>)|Proj<a1 s1 e1>(Input<t1>)|"
		"t1 := t0;e1 := e0;a1 := a0;s1 := s0"};
	const IMDType *types[] = {fix.PcrCreateInt4("type_template")->RetrieveType(),
		fix.Pmda()->PtMDType<IMDTypeBool>()};
	CDSLRule *item_rule = PdslruleParseLocal(mp,
		"Compute<Item(n0,a2,e2) a0 s0>(Input<t0>)|"
		"Compute<Item(n0,a2,e2) a1 s1>(Input<t1>)|"
		"t1 := t0;a1 := a0;s1 := s0");
	GPOS_UNITTEST_ASSERT(nullptr != item_rule);
	CDSLMatcher item_matcher(mp, item_rule);
	GPOS_RESULT result = GPOS_OK;
	for (const CHAR *text : rules)
	{
		CDSLRule *rule = PdslruleParseLocal(mp, text);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		for (ULONG column_type = 0; column_type < 2; ++column_type)
			for (ULONG value_type = 0; value_type < 2; ++value_type)
				for (ULONG null_value = 0; null_value < 2; ++null_value)
				{
					const BOOL valid = column_type == value_type;
					CExpression *input = fix.PexprLogicalGet("typed_result", 1);
					CColRef *column = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
						types[column_type], default_type_modifier);
					CExpression *value = null_value
						? CUtils::PexprScalarConstNull(mp, types[value_type], default_type_modifier)
						: value_type ? CUtils::PexprScalarConstBool(mp, true)
							: CUtils::PexprScalarConstInt4(mp, 7);
					CExpression *source = PexprProjectWithScalar(mp, input, column, value);
					CDSLModel *item_model = GPOS_NEW(mp) CDSLModel(mp);
					if (valid != item_matcher.FMatchExpression(
						(*item_rule->PfragSrc()->PopRoot()->Pdrgpsym())[0], (*source)[1], item_model))
						result = GPOS_FAILED;
					item_model->Release();
					CDSLMatcher matcher(mp, rule);
					CDSLModel *matched = GPOS_NEW(mp) CDSLModel(mp);
					if (valid != matcher.FMatch(rule->PfragSrc()->PopRoot(), source, matched))
						result = GPOS_FAILED;
					matched->Release();
					// Check construction independently, including a reused whole list.
					CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
					CColRefArray *attrs = GPOS_NEW(mp) CColRefArray(mp);
					CColRefArray *schema = GPOS_NEW(mp) CColRefArray(mp);
					schema->Append(column);
					CDSLOp *root = rule->PfragSrc()->PopRoot();
					const BOOL compute = EdslopCompute == root->Edslop();
					model->FBind((*(*root)[0]->Pdrgpsym())[0], input);
					model->FBind((*root->Pdrgpsym())[compute ? 0 : 2], (*source)[1]);
					model->FBind((*root->Pdrgpsym())[compute ? 1 : 0], attrs);
					model->FBind((*root->Pdrgpsym())[compute ? 2 : 1], schema);
					CDSLInstantiator instantiator(mp);
					CExpression *target = instantiator.PexprInstantiate(rule, model);
					if (valid != (nullptr != target))
						result = GPOS_FAILED;
					CRefCount::SafeRelease(target);
					schema->Release();
					attrs->Release();
					model->Release();
					source->Release();
					input->Release();
				}
		rule->Release();
	}
	item_rule->Release();
	return result;
}

static GPOS_RESULT
EresComputeFilterBindings(BOOL typed, BOOL subquery, BOOL correlated_items)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, typed ? "Compute<e0 a0 s0>(Filter<p0 a1 a2>(Input<t0>))|"
					"Filter<p1 a3 a4>(Compute<e1 a5 s1>(Input<t1>))|"
					"t1 := t0;e1 := e0;a5 := a0;s1 := s0;p1 := p0;a3 := "
					"a1;a4 := a2;"
					"DepsDisjoint(p0,s0);ErrorFree(e0);Deterministic(e0)"
				  : GPOPT_DSL_COMPUTE_FILTER_COMMUTE_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter = fix.PexprLogicalGet("commute_outer", 1, &pdrgpcrOuter);
	CExpression *pexprInner = fix.PexprLogicalGet("commute_inner", 1, &pdrgpcrInner);
	CExpression *pexprPred = fix.PexprPredAtom((*pdrgpcrOuter)[0]);
	if (subquery)
	{
		CExpression *nested = fix.PexprLogicalGet("commute_nested", 1);
		CExpression *filtered = fix.PexprLogicalSelect(nested, pexprPred);
		pexprPred->Release();
		nested->Release();
		pexprPred = GPOS_NEW(mp)
			CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), filtered);
	}
	CExpression *pexprSelect = fix.PexprLogicalSelect(pexprInner, pexprPred);
	CColRef *pcrDefined = fix.PcrCreateInt4("commuted_constant");
	CExpression *value = correlated_items
		? GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrOuter)[0]))
		: CUtils::PexprScalarConstInt4(mp, 1);
	CExpression *pexprProject = PexprProjectWithScalar(
		mp, pexprSelect, pcrDefined, value);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel) ||
		!checker.FCheck(prule, pmodel) || !checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalSelect != pexprTarget->Pop()->Eopid() ||
			COperator::EopLogicalProject != (*pexprTarget)[0]->Pop()->Eopid() ||
			COperator::EopLogicalGet != (*(*pexprTarget)[0])[0]->Pop()->Eopid() ||
			!(*pexprTarget)[1]->Matches(pexprPred) ||
			!pexprTarget->DeriveOutputColumns()->Equals(
				pexprProject->DeriveOutputColumns()) ||
			!pexprTarget->DeriveOuterReferences()->Equals(
				pexprProject->DeriveOuterReferences()))
		{
			eres = GPOS_FAILED;
		}
		else
		{
			// The inverse uses the same captured predicate, including nested
			// subqueries and their outer references. It must restore the tree.
			CDSLRule *reverse = PdslruleParseLocal(
				mp, typed ? "Filter<p0 a1 a2>(Compute<e0 a0 s0>(Input<t0>))|"
							"Compute<e1 a3 s1>(Filter<p1 a4 a5>(Input<t1>))|"
							"t1 := t0;a4 := a1;a5 := a2;a3 := a0;p1 := p0;s1 := "
							"s0;e1 := e0;"
							"ErrorFree(e0);Deterministic(e0);DepsDisjoint(p0,s0)"
						  : "Filter<p0 a1 a2>(Compute<e0 a0 s0>(Input<t0>))|"
							"Compute<e1 a3 s1>(Filter<p1 a4 a5>(Input<t1>))|"
							"TableEq(t1,t0);AttrsEq(a4,a1);AttrsEq(a5,a2);AttrsEq("
							"a3,a0);"
							"PredicateEq(p1,p0);SchemaEq(s1,s0);ExprListEq(e1,e0);"
							"ErrorFree(e0);Deterministic(e0);DepsDisjoint(p0,s0)");
			GPOS_UNITTEST_ASSERT(nullptr != reverse);
			CDSLModel *reversed = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher reverse_matcher(mp, reverse);
			CExpression *round_trip = nullptr;
			if (reverse_matcher.FMatch(reverse->PfragSrc()->PopRoot(),
									  pexprTarget, reversed) &&
				checker.FCheck(reverse, reversed))
			{
				round_trip = instantiator.PexprInstantiate(reverse, reversed);
			}
			if (nullptr == round_trip || !round_trip->Matches(pexprProject) ||
				!round_trip->DeriveOuterReferences()->Equals(
					pexprProject->DeriveOuterReferences()))
			{
				eres = GPOS_FAILED;
			}
			CRefCount::SafeRelease(round_trip);
			reversed->Release();
			// This is a valid Filter above Compute, but pushing it below the
			// definition it reads would introduce an unavailable column.
			CExpression *dependent = fix.PexprPredAtom(pcrDefined);
			CExpression *blocked =
				fix.PexprLogicalSelect((*pexprTarget)[0], dependent);
			CDSLModel *blocked_model = GPOS_NEW(mp) CDSLModel(mp);
			if (!reverse_matcher.FMatch(reverse->PfragSrc()->PopRoot(),
									   blocked, blocked_model) ||
				checker.FCheck(reverse, blocked_model))
			{
				eres = GPOS_FAILED;
			}
			blocked_model->Release();
			blocked->Release();
			dependent->Release();
			reverse->Release();
		}
	}

	// The same structural rule must reject a predicate that consumes a column
	// defined by the Compute layer: moving it below that definition is
	// ill-scoped.
	CExpression *pexprDefinedPred = fix.PexprPredAtom(pcrDefined);
	CExpression *pexprInvalidSelect =
		fix.PexprLogicalSelect(pexprInner, pexprDefinedPred);
	CExpression *pexprInvalidProject = PexprProjectWithScalar(
		mp, pexprInvalidSelect, pcrDefined, CUtils::PexprScalarConstInt4(mp, 1));
	CDSLModel *pmodelInvalid = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherInvalid(mp, prule);
	if (!matcherInvalid.FMatch(prule->PfragSrc()->PopRoot(), pexprInvalidProject,
							   pmodelInvalid) ||
		checker.FCheck(prule, pmodelInvalid))
	{
		eres = GPOS_FAILED;
	}
	pmodelInvalid->Release();
	pexprInvalidProject->Release();
	pexprInvalidSelect->Release();
	pexprDefinedPred->Release();

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprProject->Release();
	pexprSelect->Release();
	pexprPred->Release();
	pexprInner->Release();
	pexprOuter->Release();
	prule->Release();
	return eres;
}

static GPOS_RESULT
EresComputeContextScope()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *left_columns = nullptr, *right_columns = nullptr;
	CExpression *left = fix.PexprLogicalGet("context_left", 1, &left_columns);
	CExpression *right = fix.PexprLogicalGet("context_right", 1, &right_columns);
	(*left_columns)[0]->MarkAsUsed();
	CExpression *predicate = CUtils::PexprScalarConstBool(mp, true);
	CExpression *join = fix.PexprLogicalInnerJoin(left, right, predicate);
	CColRef *external = fix.PcrCreateInt4("context_external");
	for (BOOL compute : {false, true})
	for (ULONG target_kind : {0, 1, 2})
	for (BOOL outer : {false, true})
	for (BOOL derive : {false, true})
	for (BOOL replace : {false, true})
	for (BOOL item : {false, true})
	for (BOOL long_tail : {false, true})
	{
		if (replace && !derive) continue;
		// Replug a captured item with independently derived metadata. The
		// untouched outer reference keeps its scope; a dropped local must not
		// become a correlation. This tests construction, not join elimination.
		std::string text = compute ? "Compute<e0 a0 s0>" : "Proj<a0 s0 e0>";
		text += "(InnerJoin<p0 a1 a2>(Input<t0>,Input<t1>))|";
		text += 0 == target_kind ? "Compute<e1 a3 s1>" :
			1 == target_kind ? "Proj<a3 s1 e1>" : "Proj*<a3 s1 e1>";
		text += "(Input<t2>)|t2 := t0;s1 := s0;";
		text += item ? "Item(n0,a8,e3) := e0;Column(a6) := n0;e1 := Item(n1,a8,e3);"
			: "Context(n0) := e0;Column(a6) := n0;e1 := Context(e2,n1);e2 := e0;";
		text += replace ? "OutputAttrs(a7,t0);n1 := Column(a7);" : "n1 := Column(a6);";
		text += derive ? "a3 := ScalarDeps(e1)" : "AttrsUnion(a3,a0,a0)";
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
		for (CColRef *column : {outer ? external : (*right_columns)[0], external})
			items->Append(CUtils::PexprScalarProjectElement(mp,
				fix.PcrCreateInt4("context_item"), CUtils::PexprScalarIdent(mp, column)));
		if (long_tail)
			items->Append(CUtils::PexprScalarProjectElement(mp,
				fix.PcrCreateInt4("tail_item"), CUtils::PexprScalarIdent(mp, external)));
		join->AddRef();
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalProject(mp), join,
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model));
		CDSLInstantiator instantiator(mp);
		CExpression *rebuilt = instantiator.PexprInstantiateBinding(rule,
			(*rule->PfragTgt()->PopRoot()->Pdrgpsym())[0 == target_kind ? 0 : 2], model);
		GPOS_UNITTEST_ASSERT(nullptr != rebuilt);
		if (replace)
			GPOS_UNITTEST_ASSERT(!rebuilt->DeriveUsedColumns()->FMember((*right_columns)[0]));
		rebuilt->Release();
		CExpression *target = instantiator.PexprInstantiate(rule, model);
		const BOOL valid = outer || replace;
		if (valid != (nullptr != target))
			GPOS_TRACE_FORMAT("List scope compute=%d target_kind=%lu outer=%d derive=%d replace=%d item=%d tail=%d target=%d",
				compute, target_kind, outer, derive, replace, item, long_tail, nullptr != target);
		GPOS_UNITTEST_ASSERT(valid == (nullptr != target));
		if (nullptr != target)
		{
			GPOS_UNITTEST_ASSERT(target->DeriveOuterReferences()->Equals(source->DeriveOuterReferences()));
			CExpression *project = 2 == target_kind ? (*target)[0] : target;
			GPOS_UNITTEST_ASSERT((*project)[1]->Arity() == (*source)[1]->Arity());
			for (ULONG i = 1; i < (*source)[1]->Arity(); ++i)
				GPOS_UNITTEST_ASSERT((*(*project)[1])[i] == (*(*source)[1])[i]);
			GPOS_UNITTEST_ASSERT((*project)[1]->DeriveUsedColumns()->FMember(external));
			GPOS_UNITTEST_ASSERT(!(*project)[1]->DeriveUsedColumns()->FMember((*right_columns)[0]));
			if (replace)
				GPOS_UNITTEST_ASSERT((*project)[1]->DeriveUsedColumns()->FMember((*left_columns)[0]));
		}
		CRefCount::SafeRelease(target);
		model->Release(); source->Release(); rule->Release();
	}
	join->Release(); predicate->Release(); right->Release(); left->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresComputeRemovedOuterScope()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *left_columns = nullptr, *right_columns = nullptr;
	CExpression *left = fix.PexprLogicalGet("removed_outer_left", 1, &left_columns);
	CExpression *right = fix.PexprLogicalGet("removed_outer_right", 1, &right_columns);
	CColRef *external = fix.PcrCreateInt4("retained_outer");
	for (BOOL source_compute : {false, true})
	for (ULONG target_kind : {0, 1, 2})
	for (BOOL replace : {false, true})
	for (BOOL retained : {false, true})
	for (BOOL concat : {false, true})
	for (BOOL item : {false, true})
	{
		// Construction-domain test, not an equivalence claim: place a rebuilt
		// list above the other input. Only the removed occurrence loses its old scope;
		// another item using that same column still needs the original guard.
		std::string text = "LeftApply<p0 a10 a11 a12>(Input<t0>,";
		text += source_compute ? "Compute<e0 a0 s0>" : "Proj<a0 s0 e0>";
		text += "(Input<t1>))|";
		text += 0 == target_kind ? "Compute<e2 a1 s1>" :
			1 == target_kind ? "Proj<a1 s1 e2>" : "Proj*<a1 s1 e2>";
		text += "(Input<t2>)|t2 := t0;s1 := s0;"
			"Compare(k0,v0) := p0;Args(n3,v1) := v0;";
		text += item ? "Item(n0,a7,e4) := e0;Column(a6) := n0;e1 := Item(n1,a7,e4);"
			: "Context(n0) := e0;Column(a6) := n0;e1 := Context(e0,n1);";
		text += "a1 := ScalarDeps(e2);";
		text += replace ? "n1 := n3;" : "n1 := Column(a6);";
		text += concat ? "e3 := Item();e2 := ExprConcat(e1,e3)" : "e2 := e1";
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
		for (CColRef *column : {(*left_columns)[0], retained ? (*left_columns)[0] : external})
			items->Append(CUtils::PexprScalarProjectElement(mp,
				fix.PcrCreateInt4("moved_item"), CUtils::PexprScalarIdent(mp, column)));
		right->AddRef();
		CExpression *compute = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp),
			right, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items));
		left->AddRef();
		right_columns->AddRef();
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalLeftOuterApply(mp, right_columns, COperator::EopScalarSubquery),
			left, compute, CUtils::PexprScalarCmp(mp, CUtils::PexprScalarConstInt4(mp, 7),
				CUtils::PexprScalarConstInt4(mp, 7), IMDType::EcmptEq));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model));
		CDSLInstantiator builder(mp);
		CExpression *rebuilt = builder.PexprInstantiateBinding(rule,
			(*rule->PfragTgt()->PopRoot()->Pdrgpsym())[0 == target_kind ? 0 : 2], model);
		GPOS_UNITTEST_ASSERT(nullptr != rebuilt);
		GPOS_UNITTEST_ASSERT(rebuilt->DeriveUsedColumns()->FMember((*left_columns)[0]) == (!replace || retained));
		rebuilt->Release();
		CExpression *target = builder.PexprInstantiate(rule, model);
		const BOOL valid = replace && !retained;
		if (valid != (nullptr != target))
			GPOS_TRACE_FORMAT("removed outer source_compute=%d target_kind=%lu replace=%d retained=%d concat=%d item=%d built=%d",
				source_compute, target_kind, replace, retained, concat, item, nullptr != target);
		GPOS_UNITTEST_ASSERT(valid == (nullptr != target));
		if (nullptr != target)
		{
			CExpression *project = 2 == target_kind ? (*target)[0] : target;
			GPOS_UNITTEST_ASSERT(!(*project)[1]->DeriveUsedColumns()->FMember((*left_columns)[0]));
			GPOS_UNITTEST_ASSERT((*project)[1]->DeriveUsedColumns()->FMember(external));
			GPOS_UNITTEST_ASSERT(target->DeriveOuterReferences()->Equals(source->DeriveOuterReferences()));
		}
		CRefCount::SafeRelease(target);
		model->Release(); source->Release(); rule->Release();
	}
	right->Release(); left->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresComputeCapturedScope(BOOL constructed, BOOL derived = false)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	// Construction-domain checks, not equivalence claims: removing the right
	// input must not reinterpret its local column as an external reference.
	CDSLRule *rule = PdslruleParseLocal(mp, derived ?
		"Compute<Item(n0,a6,e0) a0 s0>(InnerJoin<p0 a1 a2>(Input<t0>,Input<t1>))|"
		"Compute<e1 a3 s1>(Input<t2>)|t2 := t0;e1 := Item(n0,a6,e0);"
		"a3 := ScalarDeps(e1);OutputAttrs(a7,e1);SchemaFromAttrs(s1,a7)" : constructed ?
		"Compute<Item(n0,a6,e0) a0 s0>(InnerJoin<p0 a1 a2>(Input<t0>,Input<t1>))|"
		"Compute<Item(n0,a6,e0) a3 s1>(Input<t2>)|t2 := t0;a3 := a0;s1 := s0" :
		"Compute<e0 a0 s0>(InnerJoin<p0 a1 a2>(Input<t0>,Input<t1>))|"
		"Compute<e1 a3 s1>(Input<t2>)|t2 := t0;e1 := e0;a3 := a0;s1 := s0");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	CColRefArray *right_columns = nullptr;
	CExpression *left = fix.PexprLogicalGet("scope_left", 1);
	CExpression *right = fix.PexprLogicalGet("scope_right", 1, &right_columns);
	CExpression *predicate = CUtils::PexprScalarConstBool(mp, true);
	CExpression *join = fix.PexprLogicalInnerJoin(left, right, predicate);
	CColRef *external = fix.PcrCreateInt4("scope_external");
	GPOS_RESULT result = GPOS_OK;
	for (BOOL outer : {false, true})
	{
		CExpression *source = PexprProjectWithScalar(mp, join,
			fix.PcrCreateInt4("scope_item"),
			CUtils::PexprScalarIdent(mp, outer ? external : (*right_columns)[0]));
		// Export and consume the same rooted Compute, including outer columns.
		// This roundtrip checks the adapter, not an optimization equivalence.
		std::string exported, error;
		if (!CDSLPlanTemplate::FSlice(mp, source, "r", {"r/0"}, &exported, &error) ||
			0 != exported.find("Compute<Item(Column("))
		{
			GPOS_TRACE_FORMAT("Compute scope export outer=%d: %s; %s",
				outer, exported.c_str(), error.c_str());
			result = GPOS_FAILED;
		}
		else
		{
			std::string rebuilt = exported;
			rebuilt.replace(rebuilt.rfind(" a0 s0>"), std::string::npos,
				" a100 s100>(Input<t100>)");
			CDSLRule *roundtrip = PdslruleParseLocal(mp, (exported + "|" + rebuilt +
				"|a100 := a0;s100 := s0;t100 := t0").c_str());
			CDSLModel *captured = GPOS_NEW(mp) CDSLModel(mp);
			CExpression *restored = nullptr;
			if (nullptr != roundtrip && CDSLMatcher(mp, roundtrip).FMatch(
				roundtrip->PfragSrc()->PopRoot(), source, captured))
				restored = CDSLInstantiator(mp).PexprInstantiate(roundtrip, captured);
			if (nullptr == restored || !restored->Matches(source) ||
				!restored->DeriveOuterReferences()->Equals(source->DeriveOuterReferences()))
				result = GPOS_FAILED;
			CRefCount::SafeRelease(restored);
			captured->Release();
			CRefCount::SafeRelease(roundtrip);
		}
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		CDSLConstraintChecker checker(mp);
		CExpression *target = nullptr;
		if (!matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model) ||
			!checker.FCheck(rule, model))
		{
			result = GPOS_FAILED;
		}
		else
		{
			CDSLInstantiator instantiator(mp);
			target = instantiator.PexprInstantiate(rule, model);
			if (outer != (nullptr != target) ||
				(nullptr != target && !target->DeriveOuterReferences()->Equals(
					source->DeriveOuterReferences())))
			{
				GPOS_TRACE_FORMAT("Captured Compute scope constructed=%d derived=%d outer=%d target=%d",
					constructed, derived, outer, nullptr != target);
				result = GPOS_FAILED;
			}
		}
		CRefCount::SafeRelease(target);
		model->Release();
		source->Release();
	}
	join->Release();
	predicate->Release();
	right->Release();
	left->Release();
	rule->Release();
	return result;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ComputeFilterCommutesWithCorrelatedPredicate()
{
	for (BOOL typed : {false, true})
	{
		for (BOOL subquery : {false, true})
		{
			for (BOOL correlated_items : {false, true})
			{
				// Legacy construction intentionally retains its existing domain.
				if (!typed && correlated_items)
				{
					continue;
				}
				const GPOS_RESULT result =
					EresComputeFilterBindings(typed, subquery, correlated_items);
				if (GPOS_OK != result)
				{
					return result;
				}
			}
		}
	}
	if (GPOS_OK != EresComputeCapturedScope(false)) return GPOS_FAILED;
	if (GPOS_OK != EresComputeCapturedScope(true)) return GPOS_FAILED;
	if (GPOS_OK != EresComputeCapturedScope(true, true)) return GPOS_FAILED;
	if (GPOS_OK != EresComputeRemovedOuterScope()) return GPOS_FAILED;
	return EresComputeContextScope();
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ComputeConditionalSafety()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp, GPOPT_DSL_COMPUTE_FILTER_COMMUTE_RULE);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("conditional_input", 1, &columns);
	CExpression *predicate = fix.PexprEqConst((*columns)[0], 1);
	CExpression *selected = fix.PexprLogicalSelect(input, predicate);
	BOOL valid = true;
	// All six BooleanTest operations are total, including on NULL. A searched
	// CASE is total only when its condition and BOTH branches are error-free.
	// Also check each operand of NULLIF and IS DISTINCT FROM independently.
	for (ULONG test = 0; test < CScalarBooleanTest::EbtSentinel + 2; test++)
	{
		const BOOL conditional = test < CScalarBooleanTest::EbtSentinel;
		for (ULONG unsafeChild = 0; unsafeChild < (conditional ? 4UL : 3UL); unsafeChild++)
		{
			CExpression *children[] = {
				conditional ? fix.PexprEqConst((*columns)[0], 1)
					: CUtils::PexprScalarIdent(mp, (*columns)[0]),
				CUtils::PexprScalarConstInt4(mp, 1),
				CUtils::PexprScalarConstNull(mp, (*columns)[0]->RetrieveType(),
					default_type_modifier)};
			if (0 != unsafeChild)
			{
				// A scalar subquery can fail with multiple rows. Wrapping it in
				// a control/comparison node must not hide that obligation.
				CColRefArray *innerCols = nullptr;
				CExpression *inner = fix.PexprLogicalGet("conditional_subquery", 1, &innerCols);
				CExpression *subquery = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, (*innerCols)[0], false, false), inner);
				children[unsafeChild - 1]->Release();
				children[unsafeChild - 1] = conditional && 1 == unsafeChild
					? GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarNullTest(mp), subquery)
					: subquery;
			}
			IMDId *type = CScalar::PopConvert(children[1]->Pop())->MdidType();
			type->AddRef();
			CExpression *scalar = nullptr;
			if (conditional)
			{
				CExpression *condition = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarBooleanTest(mp,
						static_cast<CScalarBooleanTest::EBoolTest>(test)), children[0]);
				scalar = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIf(mp, type),
					condition, children[1], children[2]);
			}
			else if (test == CScalarBooleanTest::EbtSentinel)
			{
				IMDId *comparison = (*columns)[0]->RetrieveType()->GetMdidForCmpType(IMDType::EcmptEq);
				comparison->AddRef();
				scalar = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarNullIf(mp, comparison, type), children[0], children[1]);
				children[2]->Release();
			}
			else
			{
				scalar = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIf(mp, type),
					CUtils::PexprIDF(mp, children[0], children[1]),
					CUtils::PexprScalarConstInt4(mp, 1), children[2]);
			}
			CExpression *source = PexprProjectWithScalar(mp, selected,
				fix.PcrCreateInt4("conditional_value"), scalar);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher matcher(mp, rule);
			CDSLConstraintChecker checker(mp);
			const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
			const BOOL accepted = matched && checker.FCheck(rule, model);
			valid &= matched && accepted == (0 == unsafeChild);
			if (accepted)
			{
				CDSLInstantiator instantiator(mp);
				CExpression *target = instantiator.PexprInstantiate(rule, model);
				valid &= nullptr != target &&
					COperator::EopLogicalSelect == target->Pop()->Eopid() &&
					COperator::EopLogicalProject == (*target)[0]->Pop()->Eopid() &&
					(*target)[1]->Matches(predicate) &&
					(*(*target)[0])[1]->Matches((*source)[1]) &&
					target->DeriveOutputColumns()->Equals(source->DeriveOutputColumns());
				CRefCount::SafeRelease(target);
			}
			model->Release();
			source->Release();
		}
	}
	selected->Release();
	predicate->Release();
	input->Release();
	rule->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ComputeCastSafety()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp, GPOPT_DSL_COMPUTE_IDENTITY_RULE);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("cast_input", 1, &columns);
	struct CastCase
	{
		OID source, target, function;
		BOOL binary, subquery, accepted;
	};
	const CastCase cases[] = {
		{21, 23, 313, false, false, true},
		{21, 20, 754, false, false, true},
		{23, 20, 481, false, false, true},
		{20, 23, 480, false, false, false},
		{23, 20, 100001, false, false, false},
		{23, 20, 0, false, false, false},
		{23, 23, 0, true, false, true},
		{23, 23, 0, true, true, false}};
	BOOL valid = true;
	for (const CastCase &test : cases)
	{
		IMDId *sourceType = GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, test.source);
		IMDId *targetType = GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, test.target);
		CExpression *child = nullptr;
		if (test.subquery)
		{
			input->AddRef();
			child = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubquery(mp, (*columns)[0], false, false), input);
		}
		else
		{
			child = CUtils::PexprScalarConstNull(mp,
				fix.Pmda()->RetrieveType(sourceType), default_type_modifier);
		}
		CExpression *cast = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarCast(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, test.target),
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, test.function), test.binary), child);
		CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
			fix.Pmda()->RetrieveType(targetType), default_type_modifier);
		CExpression *source = PexprProjectWithScalar(mp, input, output, cast);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		CDSLConstraintChecker checker(mp);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		const BOOL accepted = matched && checker.FCheck(rule, model);
		valid &= matched && accepted == test.accepted;
		if (accepted)
		{
			CDSLInstantiator instantiator(mp);
			CExpression *target = instantiator.PexprInstantiate(rule, model);
			valid &= nullptr != target && target->Matches(source);
			CRefCount::SafeRelease(target);
		}
		model->Release();
		source->Release();
		sourceType->Release();
		targetType->Release();
	}
	input->Release();
	rule->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_IOCoercePropertiesRoundTrip()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	const IMDType *type = fix.PcrCreateInt4("io_value")->RetrieveType();
	BOOL valid = true;
	// Both implementation functions and the value subtree contribute. A
	// missing function identity (including legacy DXL) is conservatively volatile.
	for (ULONG in = 0; in <= IMDFunction::EfsSentinel; in++)
	for (ULONG out = 0; out <= IMDFunction::EfsSentinel; out++)
	for (ULONG nested = 0; nested < 2; nested++)
	{
		CExpression *child = CUtils::PexprScalarConstNull(mp, type, default_type_modifier);
		if (nested)
		{
			child = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarCoerceViaIO(mp,
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4),
					-1, COperator::EcfExplicitCast, -1,
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100202),
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100210)), child);
		}
		CExpression *expr = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarCoerceViaIO(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4),
				-1, COperator::EcfExplicitCast, -1,
				in == IMDFunction::EfsSentinel ? nullptr :
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100200 + in),
				out == IMDFunction::EfsSentinel ? nullptr :
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100210 + out)), child);
		const ULONG expected = nested || in == IMDFunction::EfsSentinel ||
			out == IMDFunction::EfsSentinel ? IMDFunction::EfsVolatile : (in > out ? in : out);
		valid &= expr->DeriveScalarFunctionProperties()->Efs() == expected &&
			CScalar::EberNull == CScalar::EberEvaluate(mp, expr);
		CTranslatorExprToDXL toDXL(mp, fix.Pmda(), nullptr);
		CDXLNode *node = toDXL.PdxlnScalar(expr);
		CWStringDynamic *xml = CDXLUtils::SerializeScalarExpr(mp, node, true, false);
		CHAR *bytes = CDXLUtils::CreateMultiByteCharStringFromWCString(mp, xml->GetBuffer());
		CDXLNode *parsed = CDXLUtils::ParseDXLToScalarExprDXLNode(mp, bytes, nullptr);
		CTranslatorDXLToExpr fromDXL(mp, fix.Pmda());
		CExpression *restored = fromDXL.PexprTranslateScalar(parsed, nullptr);
		valid &= expr->Matches(restored) &&
			restored->DeriveScalarFunctionProperties()->Efs() == expected &&
			CScalar::EberNull == CScalar::EberEvaluate(mp, restored);
		restored->Release();
		parsed->Release();
		GPOS_DELETE_ARRAY(bytes);
		GPOS_DELETE(xml);
		node->Release();
		expr->Release();
	}
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_CollapseIndependentCompute()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_COLLAPSE_INDEPENDENT_COMPUTE_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrInput = nullptr;
	CExpression *pexprGet =
		fix.PexprLogicalGet("collapse_compute", 2, &pdrgpcrInput);
	CColRef *pcrInner = fix.PcrCreateInt4("inner_compute");
	CColRef *pcrOuter = fix.PcrCreateInt4("outer_compute");
	CExpression *pexprInner = PexprProjectWithScalar(
		mp, pexprGet, pcrInner,
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrInput)[0])));
	CExpression *pexprOuter = PexprProjectWithScalar(
		mp, pexprInner, pcrOuter,
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrInput)[1])));

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprOuter, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			COperator::EopLogicalGet != (*pexprTarget)[0]->Pop()->Eopid() ||
			2 != (*pexprTarget)[1]->Arity() ||
			pcrOuter != CScalarProjectElement::PopConvert(
				(*(*pexprTarget)[1])[0]->Pop())->Pcr() ||
			pcrInner != CScalarProjectElement::PopConvert(
				(*(*pexprTarget)[1])[1]->Pop())->Pcr() ||
			!pexprTarget->DeriveOutputColumns()->Equals(
				pexprOuter->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	// Compare the shared native kernel used by both preprocessing and xforms.
	CExpression *pexprNative = CUtils::PexprCollapseProjects(mp, pexprOuter);
	if (nullptr == pexprNative || nullptr == pexprTarget ||
		!pexprNative->Matches(pexprTarget))
	{
		eres = GPOS_FAILED;
	}
	CRefCount::SafeRelease(pexprNative);

	// The same generic rule must reject a parent expression that consumes the
	// inner Compute's definition; flattening would create an invalid same-list
	// dependency rather than an equivalent LET chain.
	CExpression *pexprDependent = PexprProjectWithScalar(
		mp, pexprInner, pcrOuter,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, pcrInner)));
	CDSLModel *pmodelDependent = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherDependent(mp, prule);
	if (!matcherDependent.FMatch(prule->PfragSrc()->PopRoot(),
								pexprDependent, pmodelDependent) ||
		checker.FCheck(prule, pmodelDependent))
	{
		eres = GPOS_FAILED;
	}

	CExpression *pexprNativeDependent =
		CUtils::PexprCollapseProjects(mp, pexprDependent);
	if (nullptr != pexprNativeDependent)
	{
		eres = GPOS_FAILED;
	}
	CRefCount::SafeRelease(pexprNativeDependent);
	pmodelDependent->Release();
	pexprDependent->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprOuter->Release();
	pexprInner->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_SplitPartiallyIndependentCompute()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_SPLIT_COMPUTE_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrInput = nullptr;
	CExpression *pexprGet =
		fix.PexprLogicalGet("split_compute", 2, &pdrgpcrInput);
	CColRef *pcrInner = fix.PcrCreateInt4("split_inner");
	CColRef *pcrMoved = fix.PcrCreateInt4("split_moved");
	CColRef *pcrResidual = fix.PcrCreateInt4("split_residual");
	CExpression *pexprInner = PexprProjectWithScalar(
		mp, pexprGet, pcrInner,
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrInput)[0])));

	CExpressionArray *pdrgpexprOuterElems =
		GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprOuterElems->Append(GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectElement(mp, pcrMoved),
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrInput)[1]))));
	pdrgpexprOuterElems->Append(GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectElement(mp, pcrResidual),
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, pcrInner))));
	CExpression *pexprOuterList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprOuterElems);
	pexprInner->AddRef();
	CExpression *pexprOuter = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), pexprInner, pexprOuterList);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprOuter, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			1 != (*pexprTarget)[1]->Arity() ||
			pcrResidual != CScalarProjectElement::PopConvert(
				(*(*pexprTarget)[1])[0]->Pop())->Pcr() ||
			COperator::EopLogicalProject != (*pexprTarget)[0]->Pop()->Eopid() ||
			2 != (*(*pexprTarget)[0])[1]->Arity() ||
			pcrMoved != CScalarProjectElement::PopConvert(
				(*(*(*pexprTarget)[0])[1])[0]->Pop())->Pcr() ||
			pcrInner != CScalarProjectElement::PopConvert(
				(*(*(*pexprTarget)[0])[1])[1]->Pop())->Pcr() ||
			COperator::EopLogicalGet != (*(*pexprTarget)[0])[0]->Pop()->Eopid() ||
			!pexprTarget->DeriveOutputColumns()->Equals(
				pexprOuter->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	// Partial movement must preserve the same residual layer as preprocessing.
	CExpression *pexprNative = CUtils::PexprCollapseProjects(mp, pexprOuter);
	if (nullptr == pexprNative || nullptr == pexprTarget ||
		!pexprNative->Matches(pexprTarget))
	{
		eres = GPOS_FAILED;
	}
	CRefCount::SafeRelease(pexprNative);
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprOuter->Release();
	pexprInner->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_SourceListDecomposition()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	// Round-trip every possible selected position; all earlier structural
	// matches fail the dependency guard and must leave no bindings behind.
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Compute<ExprConcat(e0,Item(n0,a6,e1)) a0 s0>(Compute<e2 a1 s1>(Input<t0>))|"
		"Compute<ExprConcat(e0,Item(n0,a6,e1)) a2 s2>(Compute<e3 a3 s3>(Input<t1>))|"
		"t1 := t0;e3 := e2;a2 := a0;s2 := s0;a3 := a1;s3 := s1;"
		"a4 := ScalarDeps(n0);DepsDisjoint(a4,s1);ErrorFree(n0);Deterministic(n0)");
	if (nullptr == rule) return GPOS_FAILED;
	GPOS_RESULT result = GPOS_OK;
	for (ULONG selected = 0; selected <= 4; ++selected)
	{
		CColRefArray *columns = nullptr;
		CExpression *input = fix.PexprLogicalGet("concat_input", 1, &columns);
		CColRef *innerColumn = fix.PcrCreateInt4("concat_inner");
		CExpression *inner = PexprProjectWithScalar(mp, input, innerColumn,
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, (*columns)[0])));
		CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG i = 0; i < 4; ++i)
			items->Append(GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarProjectElement(mp, fix.PcrCreateInt4("concat_output")),
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp,
					i == selected ? (*columns)[0] : innerColumn))));
		CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp),
			inner, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model);
		if (matched != (selected < 4)) result = GPOS_FAILED;
		if (matched)
		{
			if (!CDSLConstraintChecker(mp).FCheck(rule, model)) result = GPOS_FAILED;
			CDSLInstantiator instantiator(mp);
			CExpression *target = instantiator.PexprInstantiate(rule, model);
			if (nullptr == target || !source->Matches(target)) result = GPOS_FAILED;
			CRefCount::SafeRelease(target);
		}
		model->Release();
		source->Release();
		input->Release();
	}
	rule->Release();
	return result;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ComputeSrfNativeDifferential()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rules[] = {
		PdslruleParseLocal(mp, GPOPT_DSL_COLLAPSE_INDEPENDENT_COMPUTE_RULE),
		PdslruleParseLocal(mp, GPOPT_DSL_SPLIT_COMPUTE_RULE)};
	GPOS_RESULT eres = GPOS_OK;
	// Two upper elements independently vary SRF/scalar and base/lower-output
	// dependency. A third ordinary element may move or stay. Cross this with
	// lower SRF/scalar, Get/Join input, and an optional fallible scalar.
	for (ULONG mask = 0; mask < 256; mask++)
	{
		CColRefArray *inputCols = nullptr;
		CExpression *input = fix.PexprLogicalGet("srf_input", 1, &inputCols);
		CColRef *baseCol = (*inputCols)[0];
		if (mask & 64)
		{
			CExpression *right = fix.PexprLogicalGet("srf_right", 1);
			CExpression *pred = CUtils::PexprScalarConstBool(mp, true);
			CExpression *join = fix.PexprLogicalInnerJoin(input, right, pred);
			input->Release();
			right->Release();
			pred->Release();
			input = join;
		}
		CColRef *lowerCol = fix.PcrCreateInt4("lower_value");
		CExpression *lowerScalar = (mask & 16)
			? fix.PexprGenerateSeries(baseCol)
			: GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, baseCol));
		CExpression *lower = PexprProjectWithScalar(mp, input, lowerCol, lowerScalar);
		if (lowerScalar->DeriveHasNonScalarFunction() != (0 != (mask & 16)))
		{
			eres = GPOS_FAILED;
		}
		CExpressionArray *elements = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG i = 0; i < 3; i++)
		{
			const BOOL srf = i < 2 && (mask & (1UL << (2 * i)));
			const BOOL dependent = mask & (1UL << (i < 2 ? 2 * i + 1 : 5));
			CColRef *arg = dependent ? lowerCol : baseCol;
			CExpression *scalar = srf ? fix.PexprGenerateSeries(arg)
				: GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, arg));
			if (scalar->DeriveHasNonScalarFunction() != srf)
			{
				eres = GPOS_FAILED;
			}
			elements->Append(GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CScalarProjectElement(mp, fix.PcrCreateInt4("upper_value")),
				scalar));
		}
		CColRef *fallibleCol = nullptr;
		if (mask & 128)
		{
			fallibleCol = fix.PcrCreateInt4("fallible");
			CExpression *call = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarFunc(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300 + IMDFunction::EfsImmutable),
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4),
				default_type_modifier, GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("nullary")), 0, false));
			elements->Append(GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CScalarProjectElement(mp, fallibleCol), call));
		}
		lower->AddRef();
		CExpression *source = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CLogicalProject(mp), lower,
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), elements));
		CExpression *native = CUtils::PexprCollapseProjects(mp, source);
		if (fallibleCol && (*source)[1]->DeriveHasNonScalarFunction() && native)
		{
			// A fallible sibling must stay in the same ProjectSet round.
			eres = GPOS_FAILED;
		}
		if (fallibleCol && (mask & 16) && native &&
			(COperator::EopLogicalProject != (*native)[0]->Pop()->Eopid() ||
			 !(*native)[1]->DeriveDefinedColumns()->FMember(fallibleCol)))
		{
			eres = GPOS_FAILED;
		}
		ULONG accepted = 0;
		for (CDSLRule *rule : rules)
		{
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher matcher(mp, rule);
			CDSLConstraintChecker checker(mp);
			if (!matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model))
			{
				eres = GPOS_FAILED;
			}
			else if (checker.FCheck(rule, model))
			{
				accepted++;
				CDSLInstantiator instantiator(mp);
				CExpression *target = instantiator.PexprInstantiate(rule, model);
				if (nullptr == native || nullptr == target || !native->Matches(target) ||
					!source->DeriveOutputColumns()->Equals(target->DeriveOutputColumns()))
				{
					eres = GPOS_FAILED;
				}
				CRefCount::SafeRelease(target);
			}
			model->Release();
		}
		// Exactly one of concat/split applies, or both reject when nothing moves.
		if (accepted != (nullptr == native ? 0UL : 1UL))
		{
			eres = GPOS_FAILED;
		}
		CRefCount::SafeRelease(native);
		source->Release();
		lower->Release();
		input->Release();
		if (GPOS_OK != eres)
		{
			CWStringDynamic message(mp);
			message.AppendFormat(GPOS_WSZ_LIT("Compute SRF differential failed: mask=%lu"), mask);
			GPOS_TRACE(message.GetBuffer());
			break;
		}
	}
	for (CDSLRule *rule : rules)
	{
		rule->Release();
	}
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ComputeRecursiveRewrite()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRuleArray *rules = GPOS_NEW(mp) CDSLRuleArray(mp);
	rules->Append(PdslruleParseLocal(mp, GPOPT_DSL_COLLAPSE_INDEPENDENT_COMPUTE_RULE));
	rules->Append(PdslruleParseLocal(mp, GPOPT_DSL_SPLIT_COMPUTE_RULE));
	CWStringDynamic errors(mp);
	// Isolated test snapshot: do not change the production placement of either rule.
	CDSLPolicy *policy = CDSLPolicyLoader::PpolicyLoadBuffer(mp,
		"- rule: '*'\n  placement: rbo\n  phase: cleanup\n"
		"  effect: preserves_join_graph\n  order: bottom_up\n  fixpoint: true\n",
		&errors);
	CDSLPolicySnapshot *snapshot = nullptr == policy ? nullptr :
		CDSLPolicySnapshot::PsnapshotCompile(mp, rules, policy, &errors);
	CDSLRuleEngine *engine = CDSLRuleEngine::Instance();
	if (nullptr == snapshot || nullptr == engine)
	{
		GPOS_DELETE(snapshot);
		CRefCount::SafeRelease(policy);
		rules->Release();
		return GPOS_FAILED;
	}
	BOOL valid = true;
	for (ULONG depth : {3UL, 8UL, 32UL})
	{
		CColRefArray *columns = nullptr;
		CExpression *input = fix.PexprLogicalGet("recursive_compute", 1, &columns);
		CExpression *source = input;
		CExpression *native = input;
		input->AddRef();
		// Construct the same chain and the result of the native bottom-up pass.
		for (ULONG level = 0; level < depth; level++)
		{
			CColRef *output = fix.PcrCreateInt4("computed");
			CExpression *scalar = GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CScalarIdent(mp, (*columns)[0]));
			scalar->AddRef();
			CExpression *next = PexprProjectWithScalar(mp, source, output, scalar);
			source->Release();
			source = next;
			next = PexprProjectWithScalar(mp, native, output, scalar);
			native->Release();
			CExpression *collapsed = CUtils::PexprCollapseProjects(mp, next);
			native = nullptr == collapsed ? next : collapsed;
			if (nullptr != collapsed)
			{
				next->Release();
			}
		}
		const ULONG fingerprint = CExpression::HashValue(source);
		CDSLRewriteProgram program(mp, engine, snapshot, source->DeriveOutputColumns());
		CExpression *target = program.PexprRewrite(source);
		valid &= native->Matches(target) && depth - 1 == program.UlApplications() &&
			!program.FHardBudgetExhausted() && fingerprint == CExpression::HashValue(source);
		CDSLRewriteProgram again(mp, engine, snapshot, source->DeriveOutputColumns());
		CExpression *stable = again.PexprRewrite(target);
		valid &= target->Matches(stable) && 0 == again.UlApplications();
		stable->Release();
		target->Release();
		native->Release();
		source->Release();
	}

	// lower(x=base), middle(y=x,z=base), upper(w=base): split z, concat w,
	// then split w. The final residual y must still reference the lower x.
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("split_chain", 1, &columns);
	CColRef *x = fix.PcrCreateInt4("x");
	CColRef *y = fix.PcrCreateInt4("y");
	CColRef *z = fix.PcrCreateInt4("z");
	CColRef *w = fix.PcrCreateInt4("w");
	auto elem = [&](CColRef *out, CColRef *in) {
		return GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarProjectElement(mp, out),
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, in)));
	};
	CExpression *lower = PexprProjectWithScalar(mp, input, x,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, (*columns)[0])));
	CExpressionArray *middleElems = GPOS_NEW(mp) CExpressionArray(mp);
	middleElems->Append(elem(y, x));
	middleElems->Append(elem(z, (*columns)[0]));
	CExpression *middle = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalProject(mp), lower,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), middleElems));
	CExpression *source = PexprProjectWithScalar(mp, middle, w,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, (*columns)[0])));
	CExpressionArray *mergedElems = GPOS_NEW(mp) CExpressionArray(mp);
	mergedElems->Append(elem(w, (*columns)[0]));
	mergedElems->Append(elem(z, (*columns)[0]));
	mergedElems->Append(elem(x, (*columns)[0]));
	CExpression *merged = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalProject(mp), input,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), mergedElems));
	CExpression *expected = PexprProjectWithScalar(mp, merged, y,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIdent(mp, x)));
	const ULONG fingerprint = CExpression::HashValue(source);
	{
		CDSLRewriteProgram program(mp, engine, snapshot, source->DeriveOutputColumns());
		CExpression *target = program.PexprRewrite(source);
		valid &= expected->Matches(target) && 3 == program.UlApplications() &&
			!program.FHardBudgetExhausted() && fingerprint == CExpression::HashValue(source);
		CDSLRewriteProgram again(mp, engine, snapshot, source->DeriveOutputColumns());
		CExpression *stable = again.PexprRewrite(target);
		valid &= target->Matches(stable) && 0 == again.UlApplications();
		stable->Release();
		target->Release();
	}
	expected->Release();
	merged->Release();
	source->Release();
	middle->Release();
	GPOS_DELETE(snapshot);
	policy->Release();
	rules->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_ConstructTypedNullExpressions()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_TYPED_NULL_COMPUTE_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CExpression *pexprGet = nullptr;
	CExpression *pexprProject = nullptr;
	CColRefArray *pdrgpcrInput = nullptr;
	BuildProjectOverGet(
		fix, 2, 1, &pexprGet, &pexprProject, &pdrgpcrInput);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		CExpression *pexprList = nullptr == pexprTarget ? nullptr : (*pexprTarget)[1];
		CExpression *pexprElem = nullptr == pexprList || 1 != pexprList->Arity()
			? nullptr
			: (*pexprList)[0];
		if (nullptr == pexprElem ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			COperator::EopScalarProjectElement != pexprElem->Pop()->Eopid() ||
			COperator::EopScalarConst != (*pexprElem)[0]->Pop()->Eopid() ||
			!CScalarConst::PopConvert((*pexprElem)[0]->Pop())->GetDatum()->IsNull() ||
			!(*pdrgpcrInput)[0]->RetrieveType()->MDId()->Equals(
				CScalarProjectElement::PopConvert(pexprElem->Pop())
					->Pcr()->RetrieveType()->MDId()))
		{
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprProject->Release();
	pexprGet->Release();
	prule->Release();

	// Constructor/checker probes, not equivalence claims. Exercise ordered,
	// heterogeneous outputs and reject malformed captures before publication.
	prule = PdslruleParseLocal(mp,
		"Proj<a0 s0>(Input<t0>)|Compute<e0 a1 s1>(Input<t1>)|"
		"ExprNulls(e0,a0,a2)");
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	const auto *symbols = (*prule->Pdrgpcon())[0]->Pdrgpsym();
	const IMDType *types[] = {fix.PcrCreateInt4("null_template")->RetrieveType(),
		fix.Pmda()->PtMDType<IMDTypeBool>()};
	// 0: valid; 1: datum type; 2: non-NULL; 3/4: output type/typmod;
	// 5/6: output order/identity; 7/8: partial capture; 9/10: build/empty;
	// 11: captured typmod; 12: absent input; 13: arity; 14: built typmod.
	for (ULONG variant = 0; variant < 15; ++variant)
	{
		const BOOL generated = 9 == variant || 10 == variant || 14 == variant;
		const BOOL expected = 0 == variant || generated || 11 == variant;
		const ULONG count = 10 == variant ? 0 : 2;
		CColRefArray *templates = GPOS_NEW(mp) CColRefArray(mp);
		CColRefArray *outputs = GPOS_NEW(mp) CColRefArray(mp);
		CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG i = 0; i < count; ++i)
		{
			const INT typmod = 11 == variant || 14 == variant ? 42 : default_type_modifier;
			templates->Append(COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(types[i], typmod));
			CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
				3 == variant && 0 == i ? types[1] : types[i],
				4 == variant && 0 == i ? 42 : typmod);
			outputs->Append(output);
			CExpression *value = 2 == variant && 0 == i
				? CUtils::PexprScalarConstInt4(mp, 1)
				: CUtils::PexprScalarConstNull(mp,
					1 == variant && 0 == i ? types[1] : types[i], default_type_modifier);
			if (6 == variant && 0 == i)
				output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(types[i], typmod);
			items->Append(GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarProjectElement(mp, output), value));
		}
		if (5 == variant)
		{
			CColRef *first = (*outputs)[0];
			outputs->Replace(0, (*outputs)[1]);
			outputs->Replace(1, first);
		}
		if (13 == variant)
			outputs->Append((*outputs)[0]);
		CExpression *list = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarProjectList(mp), items);
		pmodel = GPOS_NEW(mp) CDSLModel(mp);
		if (12 != variant)
			pmodel->FBind((*symbols)[1], templates);
		if (!generated && 8 != variant)
			pmodel->FBind((*symbols)[0], list);
		if (!generated && 7 != variant)
			pmodel->FBind((*symbols)[2], outputs);
		if (generated)
		{
			CDSLInstantiator resolver(mp);
			CAutoRef<CExpression> first(resolver.PexprInstantiateBinding(prule, (*symbols)[0], pmodel));
			CAutoRef<CExpression> again(resolver.PexprInstantiateBinding(prule, (*symbols)[0], pmodel));
			GPOS_UNITTEST_ASSERT(nullptr != first.Value() && first.Value() == again.Value());
			GPOS_UNITTEST_ASSERT(nullptr == pmodel->PexprExpr((*symbols)[0]));
		}
		const BOOL accepted = checker.FCheck(prule, pmodel);
		if (expected != accepted)
		{
			GPOS_TRACE_FORMAT("ExprNulls capture variant %lu: expected %d, got %d",
				variant, expected, accepted);
			eres = GPOS_FAILED;
		}
		if (accepted && expected)
		{
			CExpression *bound = pmodel->PexprExpr((*symbols)[0]);
			CColRefArray *cols = pmodel->PdrgpcrAttrs((*symbols)[2]);
			if (nullptr == bound || nullptr == cols || count != bound->Arity() ||
				count != cols->Size() || !checker.FCheck(prule, pmodel) ||
				bound != pmodel->PexprExpr((*symbols)[0]) ||
				cols != pmodel->PdrgpcrAttrs((*symbols)[2]))
				eres = GPOS_FAILED;
			else
			{
				for (ULONG i = 0; i < count; ++i)
				{
					if ((*cols)[i] != CScalarProjectElement::PopConvert((*bound)[i]->Pop())->Pcr() ||
						!(*templates)[i]->RetrieveType()->MDId()->Equals((*cols)[i]->RetrieveType()->MDId()) ||
						(*templates)[i]->TypeModifier() != (*cols)[i]->TypeModifier() ||
						(generated && (*templates)[i] == (*cols)[i]))
						eres = GPOS_FAILED;
				}
			}
		}
		if (!accepted && ((7 == variant && nullptr != pmodel->PdrgpcrAttrs((*symbols)[2])) ||
			(8 == variant && nullptr != pmodel->PexprExpr((*symbols)[0]))))
			eres = GPOS_FAILED;
		pmodel->Release();
		list->Release();
		outputs->Release();
		templates->Release();
	}
	prule->Release();
	// The public builder allocates once even when output metadata is resolved
	// first through an alias. Width, type modifiers and order are not fixed.
	prule = PdslruleParseLocal(mp,
		"Proj<a0 s0>(Input<t0>)|Compute<e0 a1 s1>(Input<t1>)|"
		"OutputAttrs(a2,e1);e1 := e0;e0 := ExprNulls(a0);"
		"AttrsEmpty(a1);SchemaFromAttrs(s1,a2);t1 := t0");
	if (nullptr == prule) return GPOS_FAILED;
	const auto *attrs = (*prule->PfragSrc()->PopRoot()->Pdrgpsym())[0];
	const auto *outputs = (*(*prule->Pdrgpcon())[0]->Pdrgpsym())[0];
	const auto *expr = (*prule->PfragTgt()->PopRoot()->Pdrgpsym())[0];
	for (ULONG width : {0, 1, 3, 7})
	{
		CColRefArray *templates = GPOS_NEW(mp) CColRefArray(mp);
		for (ULONG i = 0; i < width; ++i)
			templates->Append(COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(types[i % 2], 42));
		pmodel = GPOS_NEW(mp) CDSLModel(mp);
		pmodel->FBind(attrs, templates);
		const std::string pending = CDSLPlanTemplate::ConstructedBindings(prule, pmodel);
		GPOS_UNITTEST_ASSERT(pending.find("\"complete\":false") != std::string::npos);
		GPOS_UNITTEST_ASSERT(nullptr == pmodel->PexprExpr(expr));
		ULONG failed = gpos::ulong_max;
		if (!checker.FCheck(prule, pmodel, nullptr, &failed))
		{
			GPOS_TRACE_FORMAT("Null binding width=%lu failed constraint=%lu", width, failed);
			eres = GPOS_FAILED;
		}
		CExpression *list = pmodel->PexprExpr(expr);
		CColRefArray *cols = pmodel->PdrgpcrAttrs(outputs);
		if (nullptr == list || nullptr == cols || width != list->Arity() || width != cols->Size())
		{
			GPOS_TRACE_FORMAT("Null binding width=%lu missing list=%d cols=%d", width, nullptr == list, nullptr == cols);
			eres = GPOS_FAILED;
		}
		else
		{
			const std::string constructed = CDSLPlanTemplate::ConstructedBindings(prule, pmodel);
			GPOS_UNITTEST_ASSERT(constructed.find("\"constructor\":\"ExprNulls\",\"operands\":[\"a0\"]") != std::string::npos);
			GPOS_UNITTEST_ASSERT(constructed.find("\"complete\":true") != std::string::npos);
			GPOS_UNITTEST_ASSERT(constructed.find("\"source_paths\"") == std::string::npos);
			GPOS_UNITTEST_ASSERT(list == pmodel->PexprExpr(expr));
			for (ULONG i = 0; i < width; ++i)
				if ((*cols)[i] != CScalarProjectElement::PopConvert((*list)[i]->Pop())->Pcr() ||
					(*cols)[i] == (*templates)[i] || 42 != (*cols)[i]->TypeModifier() ||
					!(*cols)[i]->RetrieveType()->MDId()->Equals(types[i % 2]->MDId()) ||
					!CScalarConst::PopConvert((*(*list)[i])[0]->Pop())->GetDatum()->IsNull())
					eres = GPOS_FAILED;
			if (!checker.FCheck(prule, pmodel) || list != pmodel->PexprExpr(expr)) eres = GPOS_FAILED;
			if (1 < width)
			{
				CColRef *first = (*cols)[0];
				cols->Replace(0, (*cols)[1]);
				cols->Replace(1, first);
				if (checker.FCheck(prule, pmodel)) eres = GPOS_FAILED;
			}
		}
		pmodel->Release();
		templates->Release();
	}
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_CollapseGbAggRuleBoundaries
//
//	@doc:
//		The proved nested-Proj* rule consumes both equal and strict grouping
//		subsets, but never treats aggregate-bearing or Local GbAgg nodes as pure
//		deduplication. These are the semantic guards of CXformCollapseGbAgg.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest_CollapseGbAggRuleBoundaries()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_COLLAPSE_DEDUP_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrInput = GPOS_NEW(mp) CColRefArray(mp);
	for (const char *name : {"k", "v", "x"})
		pdrgpcrInput->Append(fix.PcrCreateInt4(name));
	CExpression *pexprGet = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, pdrgpcrInput, GPOS_NEW(mp) IDatum2dArray(mp)));
	CColRefArray *pdrgpcrInner = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrInner->Append((*pdrgpcrInput)[0]);
	pdrgpcrInner->Append((*pdrgpcrInput)[1]);
	CColRefArray *pdrgpcrOuter = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrOuter->Append((*pdrgpcrInput)[0]);

	CExpression *pexprInner =
		fix.PexprLogicalGbAgg(pexprGet, pdrgpcrInner);
	CExpression *pexprOuter =
		fix.PexprLogicalGbAgg(pexprInner, pdrgpcrOuter);
	CDSLConstraintChecker checker(mp);
	CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
	CAutoRef<CXformCollapseGbAgg> collapse(GPOS_NEW(mp) CXformCollapseGbAgg(mp));
	CAutoRef<CXformSimplifyGbAgg> simplify(GPOS_NEW(mp) CXformSimplifyGbAgg(mp));
	auto check = [&](CExpression *source, CExpression *child, CXform::EXformPromise expected) {
		CAutoRef<CXformResult> native(GPOS_NEW(mp) CXformResult(mp));
		collapse->Transform(context.Value(), native.Value(), source);
		CExpression *reference = native->PexprNext();
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		if (nullptr == reference || COperator::EopLogicalSelect != (*reference)[0]->Pop()->Eopid() ||
			(*(*reference)[0])[0] != child || !CUtils::FScalarConstTrue((*(*reference)[0])[1]) ||
			!CDSLMatcher(mp, prule).FMatch(prule->PfragSrc()->PopRoot(), source, model.Value()) ||
			!checker.FCheck(prule, model.Value()))
			return false;
		CAutoRef<CExpression> target(CDSLInstantiator(mp).PexprInstantiate(prule, model.Value()));
		if (nullptr == target.Value() || !target->Matches(reference) ||
			!reference->DeriveOutputColumns()->Equals(target->DeriveOutputColumns()) ||
			!reference->DeriveOuterReferences()->Equals(target->DeriveOuterReferences()))
			return false;
		for (CExpression *candidate : {reference, target.Value()})
		{
			CExpressionHandle handle(mp);
			handle.Attach(candidate);
			if (simplify->Exfp(handle) != expected)
				return false;
		}
		return true;
	};
	GPOS_RESULT eres = check(pexprOuter, pexprGet, CXform::ExfpHigh) ? GPOS_OK : GPOS_FAILED;

	CColRef *external = fix.PcrCreateInt4("external");
	CAutoRef<CColRefArray> mixed(GPOS_NEW(mp) CColRefArray(mp));
	mixed->Append((*pdrgpcrInput)[0]);
	mixed->Append(external);
	CAutoRef<CColRefArray> externalOnly(GPOS_NEW(mp) CColRefArray(mp));
	externalOnly->Append(external);
	CAutoRef<CExpression> correlated(fix.PexprLogicalGbAgg(pexprGet, mixed.Value()));
	for (auto *retained : {pdrgpcrOuter, mixed.Value(), externalOnly.Value()})
	{
		CAutoRef<CExpression> top(fix.PexprLogicalGbAgg(correlated.Value(), retained));
		if (!check(top.Value(), pexprGet, CXform::ExfpHigh))
			eres = GPOS_FAILED;
	}

	// Grouping positions can repeat. The top operator retains its declared order.
	for (CColRef *second : {(*pdrgpcrInput)[1], external})
	{
		CAutoRef<CColRefArray> lowerKeys(GPOS_NEW(mp) CColRefArray(mp));
		CAutoRef<CColRefArray> upperKeys(GPOS_NEW(mp) CColRefArray(mp));
		for (CColRef *key : {(*pdrgpcrInput)[0], second, (*pdrgpcrInput)[0]})
			lowerKeys->Append(key);
		for (CColRef *key : {second, (*pdrgpcrInput)[0], second})
			upperKeys->Append(key);
		CAutoRef<CExpression> lower(fix.PexprLogicalGbAgg(pexprGet, lowerKeys.Value()));
		CAutoRef<CExpression> top(fix.PexprLogicalGbAgg(lower.Value(), upperKeys.Value()));
		if (!check(top.Value(), pexprGet, CXform::ExfpHigh))
			eres = GPOS_FAILED;
	}

	// Removing the lower group would rebind an outer column to a table column.
	CAutoRef<CColRefArray> hidden(GPOS_NEW(mp) CColRefArray(mp));
	hidden->Append((*pdrgpcrInput)[2]);
	CAutoRef<CExpression> shadowed(fix.PexprLogicalGbAgg(pexprInner, hidden.Value()));
	CAutoRef<CXformResult> rejected(GPOS_NEW(mp) CXformResult(mp));
	collapse->Transform(context.Value(), rejected.Value(), shadowed.Value());
	CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
	if (nullptr != rejected->PexprNext() ||
		!CDSLMatcher(mp, prule).FMatch(prule->PfragSrc()->PopRoot(), shadowed.Value(), model.Value()) ||
		checker.FCheck(prule, model.Value()))
		eres = GPOS_FAILED;
	else
	{
		CAutoRef<CExpression> rebound(CDSLInstantiator(mp).PexprInstantiate(prule, model.Value()));
		if (nullptr != rebound.Value()) eres = GPOS_FAILED;
	}

	// Collapse must retain the real partial stage produced by native splitting.
	CAutoRef<CXformSplitGbAgg> split(GPOS_NEW(mp) CXformSplitGbAgg(mp));
	CAutoRef<CXformResult> stages(GPOS_NEW(mp) CXformResult(mp));
	split->Transform(context.Value(), stages.Value(), pexprInner);
	CExpression *finalizer = stages->PexprNext();
	GPOS_UNITTEST_ASSERT(nullptr != finalizer);
	CExpression *local = (*finalizer)[0];
	GPOS_UNITTEST_ASSERT(COperator::EgbaggtypeLocal == CLogicalGbAgg::PopConvert(local->Pop())->Egbaggtype());
	for (auto *keys : {pdrgpcrInner, pdrgpcrOuter})
	{
		CAutoRef<CExpression> staged(fix.PexprLogicalGbAgg(finalizer, keys));
		if (!check(staged.Value(), local, CXform::ExfpHigh))
			eres = GPOS_FAILED;
	}

	// With a known proper minimal key, both candidates must keep it.
	pdrgpcrInner->AddRef();
	pdrgpcrOuter->AddRef();
	pexprInner->AddRef();
	(*pexprOuter)[1]->AddRef();
	CAutoRef<CExpression> minimized(GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalGbAgg(mp, pdrgpcrInner, pdrgpcrOuter, COperator::EgbaggtypeGlobal),
		pexprInner, (*pexprOuter)[1]));
	if (!check(minimized.Value(), pexprGet, CXform::ExfpNone))
		eres = GPOS_FAILED;

	// Three equal grouping sets can have different optimizer metadata.
	// Collapsing the top pair must leave the top grouping eligible for simplification.
	CAutoRef<CExpression> middle(fix.PexprLogicalGbAgg(minimized.Value(), pdrgpcrInner));
	CAutoRef<CExpression> upper(fix.PexprLogicalGbAgg(middle.Value(), pdrgpcrInner));
	if (!check(upper.Value(), minimized.Value(), CXform::ExfpHigh))
		eres = GPOS_FAILED;

	// An aggregate function on the inner GbAgg invalidates its Proj* view.
	CColRef *pcrAgg = fix.PcrCreateInt4("collapse_max");
	CExpression *pexprInnerAgg = fix.PexprLogicalGbAgg(
		pexprGet, pdrgpcrInner, pcrAgg, (*pdrgpcrInput)[2]);
	CExpression *pexprOuterOverAgg =
		fix.PexprLogicalGbAgg(pexprInnerAgg, pdrgpcrOuter);
	CDSLModel *pmodelAgg = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherAgg(mp, prule);
	if (matcherAgg.FMatch(prule->PfragSrc()->PopRoot(), pexprOuterOverAgg,
						pmodelAgg))
	{
		eres = GPOS_FAILED;
	}

	// A Local aggregate is an implementation stage, not a user-level Proj*.
	CExpressionArray *pdrgpexprEmpty = GPOS_NEW(mp) CExpressionArray(mp);
	CExpression *pexprEmptyList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprEmpty);
	pdrgpcrInner->AddRef();
	pexprGet->AddRef();
	CExpression *pexprInnerLocal = GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CLogicalGbAgg(
			mp, pdrgpcrInner, COperator::EgbaggtypeLocal),
		pexprGet, pexprEmptyList);
	CExpression *pexprOuterOverLocal =
		fix.PexprLogicalGbAgg(pexprInnerLocal, pdrgpcrOuter);
	CDSLModel *pmodelLocal = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherLocal(mp, prule);
	if (matcherLocal.FMatch(prule->PfragSrc()->PopRoot(),
						  pexprOuterOverLocal, pmodelLocal))
	{
		eres = GPOS_FAILED;
	}

	pmodelLocal->Release();
	pmodelAgg->Release();
	pexprOuterOverLocal->Release();
	pexprInnerLocal->Release();
	pexprOuterOverAgg->Release();
	pexprInnerAgg->Release();
	pexprOuter->Release();
	pexprInner->Release();
	pexprGet->Release();
	pdrgpcrOuter->Release();
	pdrgpcrInner->Release();
	prule->Release();
	return eres;
}

static GPOS_RESULT
EresJoinKeyBinding(BOOL shared, BOOL reverse)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, shared
		? "Proj<a0 s0>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|"
		  "Proj<a5 s1>(InnerJoin<a3 a4>(Input<t2>,Input<t3>))|"
		  "AttrsSub(a0,t0);AttrsSub(a1,t1);t2 := t0;t3 := t1;"
		  "a3 := a0;a4 := a1;a5 := a0;s1 := s0"
		: GPOPT_DSL_PROJ_REBIND_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("subset_left", 2, &pdrgpcrLeft);
	CExpression *pexprRight =
		fix.PexprLogicalGet("subset_right", 1, &pdrgpcrRight);
	// Constraint derivation needs real rows, not the fixture's opaque table id.
	IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
	for (INT value : {1, 2})
	{
		IDatumArray *row = GPOS_NEW(mp) IDatumArray(mp);
		for (INT column : {value, value * 10})
		{
			CExpression *constant = CUtils::PexprScalarConstInt4(mp, column);
			IDatum *datum = CScalarConst::PopConvert(constant->Pop())->GetDatum();
			datum->AddRef(); row->Append(datum); constant->Release();
		}
		rows->Append(row);
	}
	pdrgpcrLeft->AddRef(); pexprLeft->Release();
	pexprLeft = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, pdrgpcrLeft, rows));
	CExpressionArray *pdrgpexprEq = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprEq->Append(
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]));
	if (!reverse)
		pdrgpexprEq->Append(
			fix.PexprEqPred((*pdrgpcrLeft)[1], (*pdrgpcrRight)[0]));
	CExpression *pexprPred = CPredicateUtils::PexprConjunction(mp, pdrgpexprEq);
	CExpression *pexprJoin = fix.PexprLogicalInnerJoin(
		reverse ? pexprRight : pexprLeft, reverse ? pexprLeft : pexprRight,
		pexprPred);

	CColRefArray *pdrgpcrProject = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProject->Append((*pdrgpcrLeft)[0]);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprJoin, pdrgpcrProject);
	pdrgpcrProject->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	const BOOL matched = matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel);
	if (!reverse)
	{
		// The second equality is not implied by either input. Binding only the
		// projected first key is not a match of this source Join template.
		if (matched && checker.FCheck(prule, pmodel)) eres = GPOS_FAILED;
	}
	else if (!matched || !checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			!(*(*pexprTarget)[0])[2]->Matches(pexprPred))
		{
			eres = GPOS_FAILED;
		}
		else if (!shared)
		{
			CExpression *pexprTargetElem = (*(*pexprTarget)[1])[0];
			CScalarIdent *popTargetIdent =
				CScalarIdent::PopConvert((*pexprTargetElem)[0]->Pop());
			if ((*pdrgpcrRight)[0] != popTargetIdent->Pcr())
			{
				eres = GPOS_FAILED;
			}
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprProject->Release();
	pexprJoin->Release();
	pexprPred->Release();
	pexprLeft->Release();
	pexprRight->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_JoinKeyBindingIsComplete()
{
	for (BOOL shared : {false, true})
		for (BOOL reverse : {false, true})
			if (GPOS_OK != EresJoinKeyBinding(shared, reverse))
			{
				GPOS_TRACE_FORMAT("Join key binding failed: shared=%d reverse=%d", shared, reverse);
				return GPOS_FAILED;
			}
	return GPOS_OK;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_PreservesHiddenLimitShell()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_PROJ_REBIND_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("limit_rebind_left", 2, &pdrgpcrLeft);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet("limit_rebind_right", 2, &pdrgpcrRight);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);
	pexprPred->Release();

	pexprJoin->AddRef();
	CExpression *pexprLimit = GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CLogicalLimit(
			mp, GPOS_NEW(mp) COrderSpec(mp), true /*global*/,
			true /*has count*/, false /*top DML*/),
		pexprJoin, CUtils::PexprScalarConstInt8(mp, 0),
		CUtils::PexprScalarConstInt8(mp, 10));
	CColRefArray *pdrgpcrProject = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProject->Append((*pdrgpcrLeft)[0]);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprLimit, pdrgpcrProject);
	pdrgpcrProject->Release();
	pexprLimit->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			COperator::EopLogicalLimit != (*pexprTarget)[0]->Pop()->Eopid() ||
			COperator::EopLogicalInnerJoin !=
				(*(*pexprTarget)[0])[0]->Pop()->Eopid() ||
			!pexprProject->DeriveOutputColumns()->Equals(
				pexprTarget->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprProject->Release();
	pexprJoin->Release();
	pexprLeft->Release();
	pexprRight->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_NestedProjStarConsumesGeneratedDedup
//
//	@doc:
//		A complete Global dedup with PdrgpcrMinimal is a valid nested Proj* view,
//		but must not be eligible for root-level dedup deletion.
//---------------------------------------------------------------------------
static GPOS_RESULT
EresGeneratedDedup(BOOL specialized)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *pruleNested =
		PdslruleParseLocal(mp, GPOPT_DSL_PROJ_DEDUP_CHAIN_RULE);
	CDSLRule *pruleRoot =
		PdslruleParseLocal(mp, GPOPT_DSL_ROOT_DEDUP_DROP_RULE);
	CDSLRule *prulePreserve = PdslruleParseLocal(
		mp,
		"Proj*<a0 s0>(Input<t0>)|Proj*<a1 s1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);SchemaEq(s1,s0)");
	GPOS_UNITTEST_ASSERT(nullptr != pruleNested && nullptr != pruleRoot &&
				nullptr != prulePreserve);

	CColRefArray *pdrgpcrInput = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet(
		"generated_dedup", 2, &pdrgpcrInput, gpos::ulong_max);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInput)[0]);

	CExpressionArray *pdrgpexprEmpty = GPOS_NEW(mp) CExpressionArray(mp);
	CExpression *pexprEmptyList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprEmpty);
	pdrgpcrGroup->AddRef();
	pdrgpcrGroup->AddRef();
	pexprGet->AddRef();
	if (specialized) pdrgpcrGroup->AddRef();
	CLogicalGbAgg *aggregate = specialized
		? GPOS_NEW(mp) CLogicalGbAggDeduplicate(mp, pdrgpcrGroup,
			pdrgpcrGroup, COperator::EgbaggtypeGlobal, pdrgpcrGroup)
		: GPOS_NEW(mp) CLogicalGbAgg(mp, pdrgpcrGroup,
			pdrgpcrGroup, COperator::EgbaggtypeGlobal);
	CExpression *pexprGeneratedDedup = GPOS_NEW(mp) CExpression(
		mp, aggregate,
		pexprGet, pexprEmptyList);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprGeneratedDedup, pdrgpcrGroup);
	CDSLRulePrefixIndex index(mp);
	index.Insert(pruleRoot, 0, aggregate->Eopid());
	index.Insert(prulePreserve, 1, aggregate->Eopid());
	CAutoRef<CDSLRuleArray> candidates(index.PdrgpruleCandidates(mp, pexprGeneratedDedup));
	GPOS_UNITTEST_ASSERT(1 == candidates->Size() && prulePreserve == (*candidates.Value())[0]);

	CDSLModel *pmodelNested = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherNested(mp, pruleNested);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcherNested.FMatch(
			pruleNested->PfragSrc()->PopRoot(), pexprProject, pmodelNested) ||
		!checker.FCheck(pruleNested, pmodelNested))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(pruleNested, pmodelNested);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalGbAgg != pexprTarget->Pop()->Eopid() ||
			!pexprProject->DeriveOutputColumns()->Equals(
				pexprTarget->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	// The same provenance-marked aggregate cannot be deleted by a rule whose
	// source root itself is Proj*.
	for (BOOL preserve : {false, true})
	{
		const std::string text = "Proj*<a0 s0>(Input<t0>)|" +
			std::string(preserve ? "Proj*" : "Proj") +
			"<a1 s1>(Input<t1>)|t1 := t0;a1 := a0;s1 := s0";
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		if (nullptr == rule || CDSLMatcher(mp, rule).FMatch(
				rule->PfragSrc()->PopRoot(), pexprGeneratedDedup, model) != preserve)
			eres = GPOS_FAILED;
		else if (preserve)
		{
			auto *schema = (*rule->PfragSrc()->PopRoot()->Pdrgpsym())[1];
			auto *list = model->PexprProjList(schema);
			GPOS_UNITTEST_ASSERT(list && 1 == list->Arity() &&
				model->PexprVirtualIdentityProj(schema) == pexprGeneratedDedup);
		}
		model->Release();
		CRefCount::SafeRelease(rule);
	}
	CDSLModel *pmodelRoot = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherRoot(mp, pruleRoot);
	if (matcherRoot.FMatch(
			pruleRoot->PfragSrc()->PopRoot(), pexprGeneratedDedup, pmodelRoot))
	{
		eres = GPOS_FAILED;
	}
	CDSLModel *pmodelPreserve = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherPreserve(mp, prulePreserve);
	if (!matcherPreserve.FMatch(prulePreserve->PfragSrc()->PopRoot(),
								 pexprGeneratedDedup, pmodelPreserve))
	{
		eres = GPOS_FAILED;
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodelPreserve->Release();
	pmodelRoot->Release();
	pmodelNested->Release();
	pexprProject->Release();
	pexprGeneratedDedup->Release();
	pexprGet->Release();
	pdrgpcrGroup->Release();
	pruleRoot->Release();
	prulePreserve->Release();
	pruleNested->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_NestedProjStarConsumesGeneratedDedup()
{
	return GPOS_OK == EresGeneratedDedup(false) && GPOS_OK == EresGeneratedDedup(true)
		? GPOS_OK : GPOS_FAILED;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_InstantiateRebindsDistinctKeys
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest_InstantiateRebindsDistinctKeys()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Proj*<a0 s0>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|"
		"Proj*<a5 s1>(InnerJoin<a3 a4>(Input<t2>,Input<t3>))|"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);t2 := t0;t3 := t1;"
		"a3 := a0;a4 := a1;a5 := a1;s1 := s0");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	GPOS_RESULT result = GPOS_OK;
	for (ULONG width : {1, 2})
	{
		CColRefArray *left_cols = nullptr;
		CColRefArray *right_cols = nullptr;
		CExpression *left = fix.PexprLogicalGet("distinct_left", width, &left_cols);
		CExpression *right = fix.PexprLogicalGet("distinct_right", width, &right_cols);
		CExpressionArray *predicates = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG i = 0; i < width; ++i)
			predicates->Append(fix.PexprEqPred((*left_cols)[i], (*right_cols)[i]));
		CExpression *predicate = CPredicateUtils::PexprConjunction(mp, predicates);
		CExpression *join = fix.PexprLogicalInnerJoin(left, right, predicate);
		CExpression *source = fix.PexprLogicalGbAgg(join, left_cols);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		CDSLConstraintChecker checker(mp);
		CExpression *target = nullptr;
		if (!matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model) ||
			!checker.FCheck(rule, model))
			result = GPOS_FAILED;
		else
		{
			CDSLInstantiator instantiator(mp);
			target = instantiator.PexprInstantiate(rule, model);
			if (nullptr == target ||
				COperator::EopLogicalProject != target->Pop()->Eopid() ||
				COperator::EopLogicalGbAgg != (*target)[0]->Pop()->Eopid() ||
				!CColRef::Equals(right_cols, CLogicalGbAgg::PopConvert(
					(*target)[0]->Pop())->Pdrgpcr()) ||
				!(*(*target)[0])[0]->Matches(join) ||
				width != (*target)[1]->Arity())
				result = GPOS_FAILED;
			else
			{
				// Group on the other key, but retain the source-visible identities.
				for (ULONG i = 0; i < width; ++i)
				{
					CExpression *item = (*(*target)[1])[i];
					if ((*left_cols)[i] != CScalarProjectElement::PopConvert(
							item->Pop())->Pcr() ||
						COperator::EopScalarIdent != (*item)[0]->Pop()->Eopid() ||
						(*right_cols)[i] != CScalarIdent::PopConvert(
							(*item)[0]->Pop())->Pcr())
						result = GPOS_FAILED;
				}
			}
		}
		CRefCount::SafeRelease(target);
		model->Release();
		source->Release();
		join->Release();
		predicate->Release();
		left->Release();
		right->Release();
	}
	rule->Release();
	return result;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_InstantiateRebindsTargetAttrs()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_PROJ_REBIND_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("rebind_left", 2, &pdrgpcrLeft);
	CExpression *pexprRight =
		fix.PexprLogicalGet("rebind_right", 2, &pdrgpcrRight);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);
	pexprPred->Release();

	CColRef *pcrOutput = fix.PcrCreateInt4("projected_key");
	CExpression *pexprSourceScalar = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarIdent(mp, (*pdrgpcrLeft)[0]));
	CExpression *pexprSourceElem = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectElement(mp, pcrOutput),
		pexprSourceScalar);
	CExpressionArray *pdrgpexprElems = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprElems->Append(pexprSourceElem);
	CExpression *pexprSourceList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprElems);
	pexprJoin->AddRef();
	CExpression *pexprProject = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), pexprJoin, pexprSourceList);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalProject != pexprTarget->Pop()->Eopid() ||
			!pexprProject->DeriveOutputColumns()->Equals(
				pexprTarget->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
		else
		{
			CExpression *pexprTargetElem = (*(*pexprTarget)[1])[0];
			CScalarProjectElement *popTargetElem =
				CScalarProjectElement::PopConvert(pexprTargetElem->Pop());
			CScalarIdent *popTargetIdent =
				CScalarIdent::PopConvert((*pexprTargetElem)[0]->Pop());
			if (pcrOutput != popTargetElem->Pcr() ||
				(*pdrgpcrRight)[0] != popTargetIdent->Pcr())
			{
				eres = GPOS_FAILED;
			}
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprProject->Release();

	// Repeated inputs must map consistently, including an unchanged occurrence.
	// Exercise both orders and a valid repeated substitution through the builder.
	{
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp,
			"Proj<a0 s0>(Proj<a1 s1>(Input<t0>))|Proj<a2 s2>(Input<t1>)|"
			"TableEq(t1,t0);AttrsEq(a2,a1);SchemaEq(s2,s0)"));
		GPOS_UNITTEST_ASSERT(rule.Value());
		const auto *root = rule->PfragSrc()->PopRoot();
		const auto *nested = (*root)[0];
		const auto *input = (*nested)[0];
		for (ULONG variant = 0; variant < 3; ++variant)
		{
			CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
			CAutoRef<CColRefArray> from(GPOS_NEW(mp) CColRefArray(mp));
			CAutoRef<CColRefArray> to(GPOS_NEW(mp) CColRefArray(mp));
			for (ULONG i = 0; i < 2; ++i)
			{
				from->Append((*pdrgpcrLeft)[0]);
				to->Append((*pdrgpcrLeft)[i == variant ? 0 : 1]);
			}
			GPOS_UNITTEST_ASSERT(model->FBind((*input->Pdrgpsym())[0], pexprLeft));
			GPOS_UNITTEST_ASSERT(model->FBind((*root->Pdrgpsym())[0], from.Value()));
			GPOS_UNITTEST_ASSERT(model->FBind((*nested->Pdrgpsym())[0], to.Value()));
			auto *list = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp),
				CUtils::PexprScalarProjectElement(mp, pcrOutput,
					CUtils::PexprScalarIdent(mp, (*pdrgpcrLeft)[0])));
			GPOS_UNITTEST_ASSERT(model->FSetProjList((*root->Pdrgpsym())[1], list));
			CDSLInstantiator builder(mp);
			CAutoRef<CExpression> result(builder.PexprInstantiate(rule.Value(), model.Value()));
			GPOS_UNITTEST_ASSERT((variant == 2) == (result.Value() != nullptr));
			if (result.Value())
			{
				auto *item = (*(*result.Value())[1])[0];
				GPOS_UNITTEST_ASSERT(CScalarIdent::PopConvert((*item)[0]->Pop())->Pcr() == (*pdrgpcrLeft)[1]);
			}
		}
	}

	// A preceding key substitution may already use the other key's output
	// identity. Rebinding it back must yield pass-through, not right := right.
	pexprProject = PexprProjectWithScalar(
		mp, pexprJoin, (*pdrgpcrRight)[0],
		CUtils::PexprScalarIdent(mp, (*pdrgpcrLeft)[0]));
	pmodel = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel));
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalProject == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(0 == (*pexprTarget)[1]->Arity());
	GPOS_UNITTEST_ASSERT(pexprTarget->DeriveOutputColumns()->FMember((*pdrgpcrRight)[0]));
	pexprTarget->Release();
	pmodel->Release();
	pexprProject->Release();
	pexprJoin->Release();
	pexprLeft->Release();
	pexprRight->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_MatchBindsProjectedColumns
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest_MatchBindsProjectedColumns()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_PROJ_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CExpression *pexprGet = nullptr;
	CExpression *pexprProject = nullptr;
	CColRefArray *pdrgpcrOut = nullptr;
	BuildProjectOverGet(fix, 3 /*cols*/, 2 /*proj*/, &pexprGet, &pexprProject,
						&pdrgpcrOut);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);

	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		// <a0> must be bound to the 2 projected columns; <t0> to the Get subtree;
		// the project list must have been recorded on the model.
		const CDSLSymbol *psymAttrs =
			prule->PfragSrc()->PopRoot()->Pdrgpsym()->operator[](0);
		const CDSLSymbol *psymSchema =
			prule->PfragSrc()->PopRoot()->Pdrgpsym()->operator[](1);
		CColRefArray *pdrgpcrBound = pmodel->PdrgpcrAttrs(psymAttrs);
		if (nullptr == pdrgpcrBound || 2 != pdrgpcrBound->Size() ||
			nullptr == pmodel->PexprProjList(psymSchema))
		{
			eres = GPOS_FAILED;
		}
	}

	pmodel->Release();
	pexprGet->Release();
	pexprProject->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_InstantiatePreservesOutput
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest_InstantiatePreservesOutput()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_PROJ_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CExpression *pexprGet = nullptr;
	CExpression *pexprProject = nullptr;
	CColRefArray *pdrgpcrOut = nullptr;
	BuildProjectOverGet(fix, 3 /*cols*/, 2 /*proj*/, &pexprGet, &pexprProject,
						&pdrgpcrOut);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CExpression *pexprTgt = nullptr;

	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprProject, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator inst(mp);
		pexprTgt = inst.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTgt ||
			COperator::EopLogicalProject != pexprTgt->Pop()->Eopid())
		{
			eres = GPOS_FAILED;
		}
		else if (!pexprProject->DeriveOutputColumns()->Equals(
					 pexprTgt->DeriveOutputColumns()))
		{
			// output-column invariant
			eres = GPOS_FAILED;
		}
		else if ((*pexprTgt)[0] != pexprGet)
		{
			// relational child is the grafted Get subtree (pointer identity)
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTgt);
	pmodel->Release();
	pexprGet->Release();
	pexprProject->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_TrivialSelectContinuesDedupChain
//
//	@doc:
//		A previous Proj* -> Proj rewrite is inserted into the memo as
//		Select(pure-dedup, TRUE). Match that safe identity-Proj view and prove the
//		next Proj(Proj*) -> Proj* rule can instantiate a valid single dedup.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest_TrivialSelectContinuesDedupChain()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_PROJ_DEDUP_CHAIN_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcrInput = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet(
		"dedup_chain", 2, &pdrgpcrInput, gpos::ulong_max);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInput)[0]);
	CExpression *pexprDedup =
		fix.PexprLogicalGbAgg(pexprGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();
	CExpression *pexprTrue = CUtils::PexprScalarConstBool(mp, true);
	CExpression *pexprMarker =
		fix.PexprLogicalSelect(pexprDedup, pexprTrue);
	pexprTrue->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprMarker, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalGbAgg != pexprTarget->Pop()->Eopid() ||
			!pexprMarker->DeriveOutputColumns()->Equals(
				pexprTarget->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprGet->Release();
	pexprDedup->Release();
	pexprMarker->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_DroppedDedupFeedsParentProject
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest_DroppedDedupFeedsParentProject()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *pruleNested =
		PdslruleParseLocal(mp, GPOPT_DSL_PROJ_DEDUP_CHAIN_RULE);
	CDSLRule *pruleRoot =
		PdslruleParseLocal(mp, GPOPT_DSL_ROOT_DEDUP_DROP_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != pruleNested && nullptr != pruleRoot);

	CColRefArray *pdrgpcrUnique = nullptr;
	CExpression *pexprUnique =
		fix.PexprLogicalGet("dedup_marker_unique", 2, &pdrgpcrUnique, 0);
	CExpression *pexprTrue = CUtils::PexprScalarConstBool(mp, true);
	CExpression *pexprMarker =
		fix.PexprLogicalSelect(pexprUnique, pexprTrue);
	pexprTrue->Release();
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprMarker, pdrgpcrUnique);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, pruleNested);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(pruleNested->PfragSrc()->PopRoot(), pexprProject,
						pmodel) ||
		!checker.FCheck(pruleNested, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(pruleNested, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalGbAgg != pexprTarget->Pop()->Eopid() ||
			!pexprProject->DeriveOutputColumns()->Equals(
				pexprTarget->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	// The marker is a nested dependency carrier, not a new source-root Proj*;
	// otherwise a dedup-drop rule could repeatedly rewrite its own result.
	CDSLModel *pmodelRoot = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherRoot(mp, pruleRoot);
	if (matcherRoot.FMatch(pruleRoot->PfragSrc()->PopRoot(), pexprMarker,
						pmodelRoot))
	{
		eres = GPOS_FAILED;
	}

	// TRUE alone is insufficient: without a key the child can contain duplicate
	// full rows, so it cannot represent an already-eliminated Proj*.
	CColRefArray *pdrgpcrNonUnique = nullptr;
	CExpression *pexprNonUnique = fix.PexprLogicalGet(
		"dedup_marker_non_unique", 2, &pdrgpcrNonUnique, gpos::ulong_max);
	pexprTrue = CUtils::PexprScalarConstBool(mp, true);
	CExpression *pexprUnsafeMarker =
		fix.PexprLogicalSelect(pexprNonUnique, pexprTrue);
	pexprTrue->Release();
	CExpression *pexprUnsafeProject =
		fix.PexprLogicalProject(pexprUnsafeMarker, pdrgpcrNonUnique);
	CDSLModel *pmodelUnsafe = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherUnsafe(mp, pruleNested);
	if (matcherUnsafe.FMatch(pruleNested->PfragSrc()->PopRoot(),
						   pexprUnsafeProject, pmodelUnsafe))
	{
		eres = GPOS_FAILED;
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodelUnsafe->Release();
	pmodelRoot->Release();
	pmodel->Release();
	pexprUnsafeProject->Release();
	pexprUnsafeMarker->Release();
	pexprNonUnique->Release();
	pexprProject->Release();
	pexprMarker->Release();
	pexprUnique->Release();
	pruleRoot->Release();
	pruleNested->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjTest::EresUnittest_NoFireOnWrongRoot
//
//	@doc:
//		A Proj-rooted rule must NOT match a Select (operator-identity gate). Build
//		a Select and confirm the Proj source template fails to match.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLProjTest::EresUnittest_NoFireOnWrongRoot()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_PROJ_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 2 /*cols*/, &pdrgpcrOut);
	CExpression *pexprPred = fix.PexprPredAtom((*pdrgpcrOut)[0]);
	CExpression *pexprSelect = fix.PexprLogicalSelect(pexprGet, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);

	// must NOT match a Select
	GPOS_RESULT eres =
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSelect, pmodel)
			? GPOS_FAILED
			: GPOS_OK;

	pmodel->Release();
	pexprGet->Release();
	pexprSelect->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLProjTest::EresUnittest_TypedVirtualIdentityProject()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|"
		"t1 := t0;a1 := a0;s1 := s0");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	CDSLOp *root = rule->PfragSrc()->PopRoot();
	GPOS_RESULT result = GPOS_OK;
	for (ULONG variant = 0; variant < 5; ++variant)
	{
		CColRefArray *columns = nullptr;
		CExpression *input = fix.PexprLogicalGet("typed_virtual_project", 2, &columns);
		CColRefArray *attrs = GPOS_NEW(mp) CColRefArray(mp);
		CColRefArray *schema = GPOS_NEW(mp) CColRefArray(mp);
		CColRef *first = 3 == variant ? fix.PcrCreateInt4("missing") : (*columns)[0];
		if (4 == variant) first = (*columns)[1];  // Duplicate output in both vectors.
		attrs->Append(first);
		attrs->Append((*columns)[1]);
		schema->Append(2 == variant ? (*columns)[1] : first);
		schema->Append(2 == variant ? first : (*columns)[1]);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		model->FBind((*(*root)[0]->Pdrgpsym())[0], input);
		model->FBind((*root->Pdrgpsym())[0], attrs);
		model->FBind((*root->Pdrgpsym())[1], schema);
		if (1 != variant)
		{
			input->AddRef();
			model->FSetVirtualIdentityProj((*root->Pdrgpsym())[1], input);
		}
		CDSLInstantiator instantiator(mp);
		CExpression *target = instantiator.PexprInstantiate(rule, model);
		// No captured program is available. Only a recorded, exact column
		// identity may pass; reordered or unavailable outputs cannot be guessed.
		if ((0 == variant) != (nullptr != target) ||
			(nullptr != target && target != input))
			result = GPOS_FAILED;
		CRefCount::SafeRelease(target);
		model->Release();
		schema->Release();
		attrs->Release();
		input->Release();
	}
	rule->Release();

	// A unique SemiJoin no longer fabricates a DISTINCT capture.
	rule = PdslruleParseLocal(mp,
		"Proj*<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|"
		"t1 := t0;a1 := a0;s1 := s0;AttrsSub(a0,t0);Unique(t0,a0)");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	{
		CExpression *input = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalLeftSemiJoin(mp),
			CUtils::PexprLogicalCTGDummy(mp), CUtils::PexprLogicalCTGDummy(mp),
			CUtils::PexprScalarConstBool(mp, true));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		BOOL matched = CDSLMatcher(mp, rule).FMatch(
			rule->PfragSrc()->PopRoot(), input, model);
		if (matched)
			result = GPOS_FAILED;
		model->Release();
		input->Release();
	}
	rule->Release();
	return result;
}

// EOF
