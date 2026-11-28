//---------------------------------------------------------------------------
// Tests for generic ANY / ALL DSL matching and instantiation.
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLQuantifiedTest.h"

#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/CUtils.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLJoinMatcher.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLPlanTemplate.h"
#include "gpopt/dsl/CDSLQuantifiedMatcher.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApplyNotIn.h"
#include "gpopt/operators/CLogicalLeftAntiSemiCorrelatedApplyNotIn.h"
#include "gpopt/operators/CLogicalLeftSemiCorrelatedApplyIn.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalLeftOuterCorrelatedApply.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CNormalizer.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarFunc.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarIf.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSortGroupClause.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryAll.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubqueryNotExists.h"
#include "naucrates/md/IMDTypeBool.h"
#include "naucrates/md/IMDTypeInt4.h"
#include "naucrates/md/CMDTypeInt4GPDB.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

#define GPOPT_DSL_ANY_DISTINCT_DROP_RULE                                  \
	"Any<p0 a0>(Input<t0>,Proj*<a1 s0>(Input<t1>))|"                    \
	"Any<p1 a2>(Input<t2>,Proj<a3 s1>(Input<t3>))|"                     \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);t2 := t0;t3 := t1;"              \
	"p1 := p0;a2 := a0;a3 := a1;s1 := s0"

#define GPOPT_DSL_ALL_DISTINCT_DROP_RULE                                  \
	"All<p0 a0>(Input<t0>,Proj*<a1 s0>(Input<t1>))|"                    \
	"All<p1 a2>(Input<t2>,Proj<a3 s1>(Input<t3>))|"                     \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);t2 := t0;t3 := t1;"              \
	"p1 := p0;a2 := a0;a3 := a1;s1 := s0"

#define GPOPT_DSL_EXPRESSION_DEFINED_ANY_RULE                            \
	"Filter<p0 a0>(Input<t0>)|Any<p1 a1>(Input<t1>,Input<t2>)|"        \
	"TableEq(t1,t0);PredicateAny(p0,p1,a1,t2)"

#define GPOPT_DSL_EXPRESSION_DEFINED_ALL_RULE                            \
	"Filter<p0 a0>(Input<t0>)|All<p1 a1>(Input<t1>,Input<t2>)|"        \
	"TableEq(t1,t0);PredicateAll(p0,p1,a1,t2)"

#define GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_ANY_RULE                        \
	"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Bind<n2 a3>(Input<t1>))|" \
	"OutputAttrs(a4,t0);DepsDisjoint(e0,a3);DepsDisjoint(a4,a3);"              \
	"t1 := t0;s1 := s0;Context(n0) := e0;BoolValue(p2) := n0;"               \
	"Any(c0,v0,a2,t2) := p2;n2 := n0;n1 := Column(a3);"                      \
	"e1 := Context(e0,n1);a1 := ScalarDeps(e1)"

#define GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_ALL_RULE                        \
	"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Bind<n2 a3>(Input<t1>))|" \
	"OutputAttrs(a4,t0);DepsDisjoint(e0,a3);DepsDisjoint(a4,a3);"              \
	"t1 := t0;s1 := s0;Context(n0) := e0;BoolValue(p2) := n0;"               \
	"All(c0,v0,a2,t2) := p2;n2 := n0;n1 := Column(a3);"                      \
	"e1 := Context(e0,n1);a1 := ScalarDeps(e1)"

#define GPOPT_DSL_EXPRESSION_DEFINED_SCALAR_RULE \
	"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Bind<n2 a3>(Input<t1>))|" \
	"t1 := t0;Context(n0) := p0;Subquery(a2,t2) := n0;" \
	"n2 := n0;a3 := a2;n1 := Column(a2);p1 := Context(p0,n1);a1 := ScalarDeps(p1)"

namespace
{
CDSLRule *
PruleParse(CMemoryPool *mp, const CHAR *szRule)
{
	CWStringDynamic strErr(mp);
	return CDSLRuleParser::PdslruleParse(mp, szRule, "EQ", &strErr);
}

CExpression *
PexprQuantified(CMemoryPool *mp, CDSLTestFixture &fix, BOOL fAll,
				CExpression *pexprInner, CColRef *pcrOuter,
				CColRef *pcrInner)
{
	CExpression *pexprEq = fix.PexprEqPred(pcrOuter, pcrInner);
	CScalarCmp *popEq = CScalarCmp::PopConvert(pexprEq->Pop());
	IMDId *pmdidEq = popEq->MdIdOp();
	pmdidEq->AddRef();
	CWStringConst *pstrEq =
		GPOS_NEW(mp) CWStringConst(mp, popEq->Pstr()->GetBuffer());
	pexprEq->Release();
	COperator *pop = fAll
		? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryAll(
			  mp, pmdidEq, pstrEq, pcrInner))
		: static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryAny(
			  mp, pmdidEq, pstrEq, pcrInner));
	return GPOS_NEW(mp) CExpression(
		mp, pop, pexprInner, CUtils::PexprScalarIdent(mp, pcrOuter));
}

CExpression *
PexprPreUnnest(CMemoryPool *mp, CDSLTestFixture &fix, BOOL fAll,
			   CExpression **ppexprInnerGet)
{
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet(fAll ? "all_outer" : "any_outer", 2,
							   &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet(fAll ? "all_inner" : "any_inner", 2,
							   &pdrgpcrInner);
	*ppexprInnerGet = pexprInnerGet;
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInner)[0]);
	CExpression *pexprDistinct =
		fix.PexprLogicalGbAgg(pexprInnerGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();
	CExpression *pexprSubquery = PexprQuantified(
		mp, fix, fAll, pexprDistinct, (*pdrgpcrOuter)[0],
		(*pdrgpcrInner)[0]);
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter, pexprSubquery);
}

CExpression *
PexprProjectScalar(CMemoryPool *mp, CExpression *pexprChild,
				   CColRef *pcrOutput, CExpression *pexprScalar)
{
	CExpressionArray *pdrgpexprElems = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprElems->Append(CUtils::PexprScalarProjectElement(
		mp, pcrOutput, pexprScalar));
	CExpression *pexprList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprElems);
	pexprChild->AddRef();
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), pexprChild, pexprList);
}

GPOS_RESULT
EresPreUnnest(BOOL fAll)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CExpression *pexprInnerGet = nullptr;
	CExpression *pexprSource =
		PexprPreUnnest(mp, fix, fAll, &pexprInnerGet);
	std::string sourceTemplate;
	std::string templateError;
	GPOS_ASSERT(CDSLPlanTemplate::FSlice(mp, pexprSource, "r",
		{"r/0", "r/1"}, &sourceTemplate, &templateError));
	GPOS_ASSERT(sourceTemplate == (fAll
		? "All<p0 a0>(Input<t0>,Input<t1>)"
		: "Any<p0 a0>(Input<t0>,Input<t1>)"));
	CDSLRule *prule = PruleParse(
		mp, fAll ? GPOPT_DSL_ALL_DISTINCT_DROP_RULE
				 : GPOPT_DSL_ANY_DISTINCT_DROP_RULE);
	GPOS_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								 pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_ASSERT(nullptr != pexprTarget);
	GPOS_ASSERT((fAll ? COperator::EopLogicalLeftAntiSemiApplyNotIn
					   : COperator::EopLogicalLeftSemiApplyIn) ==
				pexprTarget->Pop()->Eopid());
	GPOS_ASSERT((*pexprTarget)[1] == pexprInnerGet);
	GPOS_ASSERT(COperator::EopScalarCmp == (*pexprTarget)[2]->Pop()->Eopid());
	GPOS_ASSERT((fAll ? IMDType::EcmptNEq : IMDType::EcmptEq) ==
		CScalarCmp::PopConvert((*pexprTarget)[2]->Pop())->ParseCmpType());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}
}  // namespace

static GPOS_RESULT
EresSharedComparisonHead()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL first_all : {false, true})
	for (BOOL shared_output : {false, true})
	{
		const std::string first = first_all ? "All" : "Any";
		const std::string second = first_all ? "Any" : "All";
		const std::string predicate = "And(" + first + "(c0,v0,a8,t1)," + second +
			"(c0,v1," + (shared_output ? "a8" : "a9") + ",t2))";
		CDSLRule *rule = PruleParse(mp, ("Filter<" + predicate + " a0>(Input<t0>)|Filter<Not(Not(" +
			predicate + ")) a1>(Input<t3>)|t3 := t0;a1 := a0").c_str());
		GPOS_ASSERT(nullptr != rule);
		for (ULONG trial = 0; trial < 6; ++trial)
		{
			CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
			CExpression *outer = fix.PexprLogicalGet("shared_head_outer", 1, &outer_cols);
			CExpression *query = fix.PexprLogicalGet("shared_head_inner", 2, &inner_cols);
			query->AddRef();
			CExpression *left = PexprQuantified(mp, fix, first_all, query, (*outer_cols)[0], (*inner_cols)[0]);
			CExpression *right_query = trial == 5
				? GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), query,
					fix.PexprEqPred((*outer_cols)[0], (*inner_cols)[1])) : query;
			IMDId *id = (*inner_cols)[0]->RetrieveType()->GetMdidForCmpType(
				trial == 2 ? IMDType::EcmptNEq : IMDType::EcmptEq);
			id->AddRef();
			auto *name = GPOS_NEW(mp) CWStringConst(mp, trial == 2 ? GPOS_WSZ_LIT("<>") : GPOS_WSZ_LIT("="));
			const CColRef *selected = (*inner_cols)[trial == 1 ? 1 : 0];
			const BOOL right_all = trial == 4 ? first_all : !first_all;
			COperator *op = right_all
				? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryAll(mp, id, name, selected))
				: static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryAny(mp, id, name, selected));
			CExpression *right = GPOS_NEW(mp) CExpression(mp, op, right_query,
				trial == 3 ? CUtils::PexprScalarConstBool(mp, true) : CUtils::PexprScalarIdent(mp, (*outer_cols)[0]));
			CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), outer,
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd), left, right));
			CDSLMatcher matcher(mp, rule);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
			GPOS_ASSERT(matched == (trial == 0 || (trial == 1 && !shared_output) || trial == 5));
			if (matched)
			{
				CDSLConstraintChecker checker(mp);
				GPOS_ASSERT(checker.FCheck(rule, model));
				CDSLInstantiator inst(mp);
				CExpression *target = inst.PexprInstantiate(rule, model);
				GPOS_ASSERT(nullptr != target);
				// Construction reuses c0 captured from the other quantifier, but
				// must restore each template quantifier and its own complete input.
				CExpression *conjunction = (*(*(*target)[1])[0])[0];
				GPOS_ASSERT(CDSLMatchView::FSameCapturedExpression((*source)[1], conjunction));
				target->Release();
			}
			model->Release();
			source->Release();
		}
		rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresComparisonOutcomeDomain()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (ULONG trial = 0; trial < 3; ++trial)
	{
		CColRefArray *cols = nullptr;
		CExpression *input = fix.PexprLogicalGet("comparison_domain", 1, &cols);
		CExpression *left = CUtils::PexprScalarIdent(mp, (*cols)[0]);
		if (1 == trial)
		{
			// Unknown error behavior in an argument must remain admissible:
			// Compare preserves argument failures, unlike failures in its head.
			left->Release();
			left = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarFunc(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300),
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4_OID),
				default_type_modifier, GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("nullary")), 0, false));
		}
		CExpression *comparison = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarCmp(mp,
			GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 2 == trial ? 100400 : GPDB_INT4_EQ_OP),
			GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("=")), IMDType::EcmptEq), left,
			CUtils::PexprScalarConstInt4(mp, 7));
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), input, comparison);
		for (BOOL call : {false, true})
		{
			const std::string expression = call ? "ValueBool(Call(h0,v0))" : "Compare(c0,v0)";
			CDSLRule *rule = PruleParse(mp, ("Filter<" + expression + " a0>(Input<t0>)|"
				"Filter<Not(Not(" + expression + ")) a1>(Input<t1>)|t1 := t0;a1 := a0").c_str());
			if (nullptr == rule) { source->Release(); return GPOS_FAILED; }
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			const BOOL matched = CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model);
			ok &= matched == (call || 2 != trial);
			if (matched)
			{
				ok &= CDSLConstraintChecker(mp).FCheck(rule, model);
				CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
				ok &= nullptr != target &&
					CDSLMatchView::FSameCapturedExpression(comparison, (*(*(*target)[1])[0])[0]);
				CRefCount::SafeRelease(target);
			}
			model->Release(); rule->Release();
		}
		std::string exported, error;
		ok &= CDSLPlanTemplate::FSlice(mp, source, "r", {"r/0"}, &exported, &error) &&
			exported.find("ValueBool(Call(") != std::string::npos;
		source->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresCapturedComparison()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	GPOS_ASSERT(nullptr == PruleParse(mp,
		"Filter<Compare(c0,v0) a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"t1 := t0;a1 := a0"));
	CDSLRule *captured = PruleParse(mp,
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"Compare(c0,v0) := p0;t1 := t0;a1 := a0;p1 := Compare(c0,v0)");
	GPOS_ASSERT(nullptr != captured);
	CColRefArray *compare_cols = nullptr;
	CExpression *compare_input = fix.PexprLogicalGet("captured_compare", 2, &compare_cols);
	CExpression *compare_pred = fix.PexprEqPred((*compare_cols)[0], (*compare_cols)[1]);
	CExpression *compare_source = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalSelect(mp), compare_input, compare_pred);
	CDSLModel *compare_model = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher compare_matcher(mp, captured);
	GPOS_ASSERT(compare_matcher.FMatch(captured->PfragSrc()->PopRoot(), compare_source, compare_model));
	CDSLConstraintChecker compare_checker(mp);
	GPOS_ASSERT(compare_checker.FCheck(captured, compare_model));
	CDSLInstantiator compare_inst(mp);
	CExpression *compare_target = compare_inst.PexprInstantiate(captured, compare_model);
	GPOS_ASSERT(nullptr != compare_target);
	GPOS_ASSERT(CDSLMatchView::FSameCapturedExpression(
		(*compare_source)[1], (*compare_target)[1]));
	compare_target->Release();
	compare_model->Release();
	compare_source->Release();
	captured->Release();
	for (BOOL all : {false, true})
	{
		const std::string source_rule = "Filter<" + std::string(all ? "All" : "Any") +
			"(c0,Args(n0,Args()),a1,t1) a0>(Input<t0>)|";
		const std::string target_rule =
			"SemiJoin<p1 a2 a3>(Input<t2>,Input<t3>)|"
			"t2 := t0;t3 := t1;a2 := a0;a3 := a1;"
			"p1 := Compare(c0,v1);v1 := Args(n0,v2);"
			"v2 := Args(n1,v3);n1 := Column(a1);v3 := Args()";
		CDSLRule *rule = PruleParse(mp, (source_rule + target_rule).c_str());
		GPOS_ASSERT(nullptr != rule);
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("compare_outer", 1, &outer_cols);
		CExpression *inner = fix.PexprLogicalGet("compare_inner", 1, &inner_cols);
		CExpression *quantified = PexprQuantified(mp, fix, all, inner,
			(*outer_cols)[0], (*inner_cols)[0]);
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), outer, quantified);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		GPOS_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_ASSERT(nullptr != target);
		CExpression *comparison = (*target)[2];
		GPOS_ASSERT(COperator::EopScalarCmp == comparison->Pop()->Eopid());
		GPOS_ASSERT(CScalarCmp::PopConvert(comparison->Pop())->MdIdOp()->Equals(
			CScalarSubqueryQuantified::PopConvert(quantified->Pop())->MdIdOp()));
		GPOS_ASSERT(CDSLMatchView::FSameCapturedExpression((*comparison)[0], (*quantified)[1]));
		GPOS_ASSERT((*comparison)[1]->DeriveUsedColumns()->FMember((*inner_cols)[0]));
		target->Release();
		const std::string too_many = source_rule + target_rule.substr(0,
			target_rule.find("v3 := Args()")) + "v3 := Args(n1,v4);v4 := Args()";
		CDSLRule *bad_rule = PruleParse(mp, too_many.c_str());
		GPOS_ASSERT(nullptr != bad_rule);
		CDSLModel *bad_model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher bad_matcher(mp, bad_rule);
		GPOS_ASSERT(bad_matcher.FMatch(bad_rule->PfragSrc()->PopRoot(), source, bad_model));
		GPOS_ASSERT(nullptr == inst.PexprInstantiate(bad_rule, bad_model));
		bad_model->Release();
		bad_rule->Release();
		// Quantifier arguments omit the selected RHS column; Compare needs both operands.
		const std::string quant = all ? "All" : "Any";
		const std::string missing_rhs = "Filter<p0 a0>(Input<t0>)|" + quant +
			"<p1 a1>(Input<t1>,Input<t2>)|t1 := t0;" + quant +
			"(c0,v0,a3,t3) := p0;a1 := a3;t2 := t3;p1 := Compare(c0,v0)";
		CDSLRule *incomplete = PruleParse(mp, missing_rhs.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != incomplete);
		CDSLModel *incomplete_model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, incomplete).FMatch(
			incomplete->PfragSrc()->PopRoot(), source, incomplete_model));
		GPOS_UNITTEST_ASSERT(checker.FCheck(incomplete, incomplete_model));
		GPOS_UNITTEST_ASSERT(nullptr == inst.PexprInstantiate(incomplete, incomplete_model));
		incomplete_model->Release();
		incomplete->Release();
		model->Release();
		source->Release();
		rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedInnerFilterRewrite()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	{
		const std::string quant = all ? "All" : "Any";
		const std::string text = quant +
			"<p0 a0>(Input<t0>,Filter<Not(Not(p1)) a1>(Input<t1>))|" + quant +
			"<p2 a2>(Input<t2>,Filter<p3 a3>(Input<t3>))|"
			"t2 := t0;t3 := t1;p2 := p0;a2 := a0;p3 := p1;a3 := a1";
		CDSLRule *rule = PruleParse(mp, text.c_str());
		GPOS_ASSERT(nullptr != rule);
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("inner_rewrite_outer", 1, &outer_cols);
		CExpression *inner = fix.PexprLogicalGet("inner_rewrite_inner", 2, &inner_cols);
		CExpression *predicate = fix.PexprEqPred((*inner_cols)[0], (*inner_cols)[1]);
		CExpression *filtered = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			inner, CUtils::PexprNegate(mp, CUtils::PexprNegate(mp, predicate)));
		CExpression *quantified = PexprQuantified(mp, fix, all, filtered,
			(*outer_cols)[0], (*inner_cols)[0]);
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), outer, quantified);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		GPOS_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_ASSERT(nullptr != target);
		GPOS_ASSERT(target->Pop()->Eopid() == (all
			? COperator::EopLogicalLeftAntiSemiApplyNotIn
			: COperator::EopLogicalLeftSemiApplyIn));
		GPOS_ASSERT((*(*target)[1])[0] == inner);
		GPOS_ASSERT(CDSLMatchView::FSameCapturedExpression(predicate, (*(*target)[1])[1]));
		GPOS_ASSERT((*CLogicalApply::PopConvert(target->Pop())->PdrgPcrInner())[0] == (*inner_cols)[0]);
		target->Release();
		model->Release();
		source->Release();
		rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresRelationalToScalarQuantifier()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	for (BOOL correlated : {false, true})
	for (BOOL post_apply : {false, true})
	for (ULONG invalid = 0; invalid < (post_apply ? 3 : 2); ++invalid)
	{
		const std::string quant = all ? "All" : "Any";
		const std::string text = quant + "<p0 a0>(Input<t0>,Input<t1>)|Filter<" + quant +
			"(c0,Args(n0,Args()),a2,t3) a1>(Input<t2>)|"
			"Compare(c0,v0) := p0;Args(n0,v1) := v0;Args(n1,v2) := v1;"
			"Column(a2) := n1;Args() := v2;t2 := t0;t3 := t1;a1 := a0";
		CDSLRule *rule = PruleParse(mp, text.c_str());
		GPOS_ASSERT(nullptr != rule);
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("scalar_outer", 1, &outer_cols);
		CExpression *inner = fix.PexprLogicalGet("scalar_inner", 2, &inner_cols);
		if (correlated)
			inner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), inner,
				fix.PexprEqPred((*inner_cols)[0], (*outer_cols)[0]));
		// Invalid cases: select an outer-only column, or let Apply metadata
		// name a different inner column from its comparison's right operand.
		CColRef *selected = invalid == 1 ? (*outer_cols)[0] : (*inner_cols)[1];
		CColRef *carrier_output = invalid == 2 ? (*inner_cols)[0] : selected;
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), outer,
			PexprQuantified(mp, fix, all, inner, (*outer_cols)[0], selected));
		CExpression *expected = source;
		expected->AddRef();
		if (post_apply)
		{
			CExpression *comparison = CDSLQuantifiedMatcher::PexprComparison(mp, (*source)[1]);
			if (all && !correlated)
			{
				CExpression *inverse = CDSLMatchView::PexprInverseComparison(mp, comparison);
				comparison->Release();
				comparison = inverse;
			}
			outer->AddRef();
			inner->AddRef();
			source->Release();
			if (all)
				source = correlated
					? CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApplyNotIn>(mp, outer, inner,
						carrier_output, COperator::EopScalarSubqueryAll, comparison)
					: CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApplyNotIn>(mp, outer, inner,
						carrier_output, COperator::EopScalarSubqueryAll, comparison);
			else
				source = correlated
					? CUtils::PexprLogicalApply<CLogicalLeftSemiCorrelatedApplyIn>(mp, outer, inner,
						carrier_output, COperator::EopScalarSubqueryAny, comparison)
					: CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(mp, outer, inner,
						carrier_output, COperator::EopScalarSubqueryAny, comparison);
		}
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		GPOS_ASSERT(matched == (invalid == 0));
		if (invalid != 0)
		{
			model->Release();
			source->Release();
			expected->Release();
			rule->Release();
			continue;
		}
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_ASSERT(nullptr != target);
		GPOS_ASSERT(CDSLMatchView::FSameCapturedExpression(expected, target));
		target->Release();
		std::string bad_text = text;
		bad_text.replace(bad_text.find("Args() := v2"), 12,
			"Args(n2,v3) := v2;Args() := v3");
		CDSLRule *bad_rule = PruleParse(mp, bad_text.c_str());
		GPOS_ASSERT(nullptr != bad_rule);
		CDSLModel *bad_model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher bad_matcher(mp, bad_rule);
		GPOS_ASSERT(!bad_matcher.FMatch(bad_rule->PfragSrc()->PopRoot(), source, bad_model));
		bad_model->Release();
		bad_rule->Release();
		model->Release();
		source->Release();
		expected->Release();
		rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresSharedScalarAndQuantifiedComparison()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	for (BOOL scalar_first : {false, true})
	for (BOOL same_head : {false, true})
	{
		const std::string quant = std::string(all ? "All" : "Any") + "(c0,v0,a2,t1)";
		const std::string predicate = scalar_first ? "And(p0," + quant + ")"
			: "And(" + quant + ",p0)";
		const std::string text = "Filter<" + predicate + " a0>(Input<t0>)|"
			"Filter<Not(Not(" + predicate + ")) a1>(Input<t2>)|"
			"Compare(c0,v1) := p0;t2 := t0;a1 := a0";
		CDSLRule *rule = PruleParse(mp, text.c_str());
		GPOS_ASSERT(nullptr != rule);
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("shared_scalar_outer", 2, &outer_cols);
		CExpression *inner = fix.PexprLogicalGet("shared_scalar_inner", 1, &inner_cols);
		CExpression *scalar = fix.PexprEqPred((*outer_cols)[0], (*outer_cols)[1]);
		if (!same_head)
		{
			CExpression *different = CDSLMatchView::PexprInverseComparison(mp, scalar);
			scalar->Release();
			scalar = different;
		}
		CExpression *quantified = PexprQuantified(mp, fix, all, inner,
			(*outer_cols)[0], (*inner_cols)[0]);
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), outer, GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd),
				scalar_first ? scalar : quantified, scalar_first ? quantified : scalar));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		GPOS_ASSERT(matched == same_head);
		if (matched)
		{
			CDSLConstraintChecker checker(mp);
			GPOS_ASSERT(checker.FCheck(rule, model));
			CDSLInstantiator inst(mp);
			CExpression *target = inst.PexprInstantiate(rule, model);
			GPOS_ASSERT(nullptr != target);
			GPOS_ASSERT(CDSLMatchView::FSameCapturedExpression((*source)[1], (*(*(*target)[1])[0])[0]));
			target->Release();
		}
		model->Release();
		source->Release();
		rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedInnerBooleanConstruction()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	for (BOOL correlated : {false, true})
	{
		const std::string quant = all ? "All" : "Any";
		const std::string text = quant +
			"<p0 a0>(Input<t0>,Filter<Or(p1,p2) a1 a4>(Input<t1>))|" + quant +
			"<p3 a3>(Input<t2>,Filter<Not(And(Not(p4),Not(p5))) a6 a5>(Input<t3>))|"
			"t2 := t0;t3 := t1;p3 := p0;a3 := a0;p4 := p1;p5 := p2;a6 := a1;a5 := a4";
		CDSLRule *rule = PruleParse(mp, text.c_str());
		GPOS_ASSERT(nullptr != rule);
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("boolean_outer", 1, &outer_cols);
		CExpression *inner = fix.PexprLogicalGet("boolean_inner", 2, &inner_cols);
		CExpression *left = fix.PexprEqPred((*inner_cols)[0], (*inner_cols)[1]);
		CExpression *right = fix.PexprEqPred((*inner_cols)[1],
			correlated ? (*outer_cols)[0] : (*inner_cols)[0]);
		CExpression *filtered = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), inner,
			GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopOr), left, right));
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), outer,
			PexprQuantified(mp, fix, all, filtered, (*outer_cols)[0], (*inner_cols)[0]));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		GPOS_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_ASSERT(nullptr != target);
		CLogicalApply *apply = CLogicalApply::PopConvert(target->Pop());
		GPOS_ASSERT(apply->FCorrelated() == correlated);
		GPOS_ASSERT(apply->EopidOriginSubq() == (all
			? COperator::EopScalarSubqueryAll : COperator::EopScalarSubqueryAny));
		GPOS_ASSERT((*apply->PdrgPcrInner())[0] == (*inner_cols)[0]);
		GPOS_ASSERT((*(*target)[1])[0] == inner);
		left->AddRef();
		right->AddRef();
		CExpression *expected = CUtils::PexprNegate(mp, GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd),
			CUtils::PexprNegate(mp, left), CUtils::PexprNegate(mp, right)));
		GPOS_ASSERT(CDSLMatchView::FSameCapturedExpression(expected, (*(*target)[1])[1]));
		GPOS_ASSERT((*target)[1]->HasOuterRefs() == correlated);
		expected->Release();
		target->Release();
		model->Release();
		// Dependency partitions govern runtime applicability, not the captured
		// predicate's meaning. Reject incorrect local/outer metadata here.
		std::string bad_text = text;
		bad_text.replace(bad_text.find("a5 := a4"), 8, "a5 := a1");
		CDSLRule *bad_rule = PruleParse(mp, bad_text.c_str());
		GPOS_ASSERT(nullptr != bad_rule);
		CDSLModel *bad_model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher bad_matcher(mp, bad_rule);
		GPOS_ASSERT(bad_matcher.FMatch(bad_rule->PfragSrc()->PopRoot(), source, bad_model));
		GPOS_ASSERT(nullptr == inst.PexprInstantiate(bad_rule, bad_model));
		bad_model->Release();
		bad_rule->Release();
		source->Release();
		rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresConstructedQuantifiedPredicate()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	{
		const std::string quant = all ? "All" : "Any";
		const std::string rule_text =
			"Filter<" + quant + "(c0,Args(n0,Args()),a2,t1) a0>(Input<t0>)|" +
			quant + "<p1 a3>(Input<t2>,Input<t3>)|" +
			"Column(a1) := n0;t2 := t0;t3 := t1;a3 := a1;"
			"n1 := Column(a2);v3 := Args();v2 := Args(n1,v3);"
			"v1 := Args(n0,v2);p1 := Compare(c0,v1)";
		CDSLRule *rule = PruleParse(mp, rule_text.c_str());
		GPOS_ASSERT(nullptr != rule);
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("built_quant_outer", 1, &outer_cols);
		CExpression *inner = fix.PexprLogicalGet("built_quant_inner", 1, &inner_cols);
		CExpression *quantified = PexprQuantified(mp, fix, all, inner,
			(*outer_cols)[0], (*inner_cols)[0]);
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), outer, quantified);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		GPOS_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_ASSERT(nullptr != target);
		GPOS_ASSERT(target->Pop()->Eopid() == (all
			? COperator::EopLogicalLeftAntiSemiApplyNotIn
			: COperator::EopLogicalLeftSemiApplyIn));
		target->Release();
		std::string invalid = rule_text;
		invalid.replace(invalid.find("a3 := a1"), 8, "a3 := a2");
		CDSLRule *bad_rule = PruleParse(mp, invalid.c_str());
		GPOS_ASSERT(nullptr != bad_rule);
		CDSLModel *bad_model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher bad_matcher(mp, bad_rule);
		GPOS_ASSERT(bad_matcher.FMatch(bad_rule->PfragSrc()->PopRoot(), source, bad_model));
		GPOS_ASSERT(checker.FCheck(bad_rule, bad_model));
		CDSLInstantiator bad_inst(mp);
		GPOS_ASSERT(nullptr == bad_inst.PexprInstantiate(bad_rule, bad_model));
		bad_model->Release();
		bad_rule->Release();
		model->Release();
		source->Release();
		rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresSubqueryOutputBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	// These are typed-port probes. Full relational phase/consumer checks live
	// in the native-off suites; function and window ports are not SELECT lists.
	for (ULONG kind = 0; kind < 8; ++kind)
	{
		const BOOL scalar = kind < 4;
		const CHAR *source = kind == 0 ? "p0" : kind == 2 ? "w0" : kind == 3 ? "f0" : "e0";
		const CHAR *target = kind == 0 ? "p1" : kind == 2 ? "w1" : kind == 3 ? "f1" : "e1";
		const CHAR *srcOp = kind == 0 ? "Filter<p0 a0>" : kind == 2 ? "WindowRows<a0 o0 w0>" :
			kind == 3 ? "Agg<a0 a1 f0 s0 p0>" : "Compute<e0 a0 s0>";
		const CHAR *tgtOp = kind == 0 ? "Filter<p1 a1>" : kind == 2 ? "WindowRows<a1 o1 w1>" :
			kind == 3 ? "Agg<a5 a6 f1 s1 p1>" : "Compute<e1 a1 s1>";
		const std::string capture = scalar ? "Subquery(a2,t2) := n0;a3 := a2;" :
			std::string("BoolValue(p2) := n0;") + (kind == 4 ? "Exists(t2) := p2;" :
			kind == 5 ? "Not(p3) := p2;Exists(t2) := p3;" :
			kind == 6 ? "Any(c0,v0,a2,t2) := p2;" : "All(c0,v0,a2,t2) := p2;");
		const std::string text = std::string(srcOp) + "(Input<t0>)|" + tgtOp +
			"(Bind<n2 a3>(Input<t1>))|OutputAttrs(a8,t0);DepsDisjoint(" + (kind == 3 ? "a1" : source) +
			",a3);DepsDisjoint(a8,a3);t1 := t0;Context(n0) := " + source + ";" + capture +
			"n2 := n0;n1 := Column(a3);" + target + " := Context(" + source + ",n1);" +
			(kind == 2 ? "a1 := a0;o1 := o0" : kind == 3 ? "a5 := a0;a6 := a1;s1 := s0;p1 := p0" :
			kind == 0 ? "a1 := ScalarDeps(p1)" : "a1 := ScalarDeps(e1);s1 := s0");
		CWStringDynamic error(mp);
		CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp, text.c_str(), nullptr, &error));
		if (nullptr == rule.Value()) { GPOS_TRACE_FORMAT("port kind=%d", kind); GPOS_TRACE(error.GetBuffer()); }
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		const ULONG port = kind == 2 || kind == 3 ? 2 : 0;
		const CDSLSymbol *src = (*rule->PfragSrc()->PopRoot()->Pdrgpsym())[port];
		const CDSLSymbol *dst = (*rule->PfragTgt()->PopRoot()->Pdrgpsym())[port];
		const CDSLSymbol *table = (*(*rule->PfragSrc()->PopRoot())[0]->Pdrgpsym())[0];
		const CDSLSymbol *output = (*(*rule->PfragTgt()->PopRoot())[0]->Pdrgpsym())[1];
		std::vector<const CDSLSymbol *> captures;
		for (ULONG i = 0; i < rule->Pexprdefs()->UlDefinitions(); ++i)
		{
			const auto *def = rule->Pexprdefs()->PdefAt(i);
			if (CDSLExpressionDefinitions::EMatch != def->Binding()) continue;
			for (ULONG j = 0; j < def->Arity(); ++j) captures.push_back(def->PsymOperand(j));
		}
		CColRefArray *outerCols = nullptr, *innerCols = nullptr;
		CAutoRef<CExpression> outer(fix.PexprLogicalGet("capture_outer", 2, &outerCols));
		CAutoRef<CExpression> inner(fix.PexprLogicalGet("capture_inner", 1, &innerCols));
		const auto value = [&](BOOL valid) {
			inner->AddRef();
			CColRef *selected = valid ? (*innerCols)[0] : (*outerCols)[1];
			if (scalar)
			{
				CExpression *subquery = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, selected, false, false), inner.Value());
				return kind == 3 ? subquery : CUtils::PexprScalarCmp(mp, (*outerCols)[0], subquery, IMDType::EcmptEq);
			}
			if (kind < 6) return GPOS_NEW(mp) CExpression(mp, kind == 4
				? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryExists(mp))
				: GPOS_NEW(mp) CScalarSubqueryNotExists(mp), inner.Value());
			return PexprQuantified(mp, fix, kind == 7, inner.Value(), (*outerCols)[0], selected);
		};
		const auto container = [&](const std::vector<CExpression *> &values) {
			auto *items = GPOS_NEW(mp) CExpressionArray(mp);
			for (CExpression *expr : values)
			{
				expr->AddRef();
				if (kind == 0) { items->Append(expr); continue; }
				if (kind == 3)
				{
					CAutoRef<CExpression> function(CUtils::PexprAgg(mp, fix.Pmda(),
						IMDType::EaggMax, (*innerCols)[0], false, false));
					CExpression *withArgument = CDSLExprListUtils::PexprReplaceAt(mp, function.Value(), {0, 0}, expr);
					expr->Release(); expr = withArgument;
					GPOS_UNITTEST_ASSERT(nullptr != expr);
				}
				CColRef *label = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
					kind == 3 ? static_cast<const IMDType *>(fix.Pmda()->PtMDType<IMDTypeInt4>()) :
					fix.Pmda()->PtMDType<IMDTypeBool>(), default_type_modifier);
				items->Append(CUtils::PexprScalarProjectElement(mp, label, expr));
			}
			return kind == 0 ? CUtils::PexprScalarBoolOp(mp, CScalarBoolOp::EboolopAnd, items) :
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items);
		};
		CDSLMatcher matcher(mp, rule.Value());
		CDSLConstraintChecker checker(mp);
		const auto match = [&](CExpression *portValue, CDSLModel *model) {
			if (kind == 3)
			{
				CAutoRef<CColRefArray> deps(portValue->DeriveUsedColumns()->Pdrgpcr(mp));
				if (!model->FBind((*rule->PfragSrc()->PopRoot()->Pdrgpsym())[1], deps.Value())) return false;
			}
			return model->FBind(table, outer.Value()) && matcher.FMatchExpression(src, portValue, model);
		};
		CAutoRef<CExpression> scalarValue(value(true));
		CAutoRef<CExpression> original(container({scalarValue.Value()}));
		CAutoRef<CDSLModel> baseline(GPOS_NEW(mp) CDSLModel(mp));
		const BOOL matched = match(original.Value(), baseline.Value());
		const CDSLConstraint *failed = nullptr;
		const BOOL checked = matched && checker.FCheck(rule.Value(), baseline.Value(), &failed);
		if (!checked) GPOS_TRACE_FORMAT("port kind=%d matched=%d failed_constraint=%d", kind, matched,
			nullptr == failed ? -1 : static_cast<INT>(failed->Edslcon()));
		GPOS_UNITTEST_ASSERT(checked);
		CColRef *marker = (*baseline->PdrgpcrAttrs(output))[0];
		CDSLInstantiator inst(mp);
		CAutoRef<CExpression> lowered(inst.PexprInstantiateBinding(rule.Value(), dst, baseline.Value()));
		GPOS_UNITTEST_ASSERT(nullptr != lowered.Value() && !lowered->DeriveHasSubquery());
		for (ULONG replay = 0; replay < 3; ++replay)
		{
			GPOS_UNITTEST_ASSERT(match(original.Value(), baseline.Value()) && checker.FCheck(rule.Value(), baseline.Value()));
			GPOS_UNITTEST_ASSERT((*baseline->PdrgpcrAttrs(output))[0] == marker);
			CDSLInstantiator again(mp);
			CAutoRef<CExpression> copy(again.PexprInstantiateBinding(rule.Value(), dst, baseline.Value()));
			GPOS_UNITTEST_ASSERT(nullptr != copy.Value() && copy->Matches(lowered.Value()));
		}
		// A capture conflict must not publish any of that failed Context's peers.
		for (const CDSLSymbol *symbol : captures)
		for (BOOL compatible : {false, true})
		{
			CAutoRef<CDSLModel> probe(GPOS_NEW(mp) CDSLModel(mp));
			CRefCount *bound = baseline->PvalLookup(symbol);
			GPOS_UNITTEST_ASSERT(nullptr != bound);
			if (compatible) bound->AddRef();
			else if (EdslsymAttrs == symbol->Esymkind())
			{
				auto *columns = GPOS_NEW(mp) CColRefArray(mp);
				columns->Append((*outerCols)[1]); bound = columns;
			}
			else if (EdslsymTable == symbol->Esymkind()) { bound = outer.Value(); bound->AddRef(); }
			else if (EdslsymValueList == symbol->Esymkind()) bound = GPOS_NEW(mp) CExpressionArray(mp);
			else bound = CUtils::PexprScalarConstBool(mp, false);
			GPOS_UNITTEST_ASSERT(probe->FBind(symbol, bound));
			const BOOL matched = match(original.Value(), probe.Value());
			GPOS_UNITTEST_ASSERT(matched == compatible && probe->PvalLookup(symbol) == bound);
			if (!matched)
				for (const CDSLSymbol *peer : captures)
					if (peer != symbol) GPOS_UNITTEST_ASSERT(nullptr == probe->PvalLookup(peer));
			bound->Release();
		}
		// Equal expression pointers still represent distinct occurrences. Only
		// the selected path is replaced; the second occurrence remains intact.
		for (BOOL nested : {false, true})
		{
			scalarValue->AddRef();
			if (nested && kind == 3) fix.Pmda()->PtMDType<IMDTypeInt4>()->MDId()->AddRef();
			CAutoRef<CExpression> first(!nested ? scalarValue.Value() : kind == 3
				? GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIf(mp,
					fix.Pmda()->PtMDType<IMDTypeInt4>()->MDId()), CUtils::PexprScalarConstBool(mp, true),
					scalarValue.Value(), CUtils::PexprScalarConstInt4(mp, 0))
				: CUtils::PexprNegate(mp, scalarValue.Value()));
			CAutoRef<CExpression> shared(container({first.Value(), scalarValue.Value()}));
			CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
			GPOS_UNITTEST_ASSERT(match(shared.Value(), model.Value()) && checker.FCheck(rule.Value(), model.Value()));
			CDSLInstantiator builder(mp);
			CAutoRef<CExpression> changed(builder.PexprInstantiateBinding(rule.Value(), dst, model.Value()));
			GPOS_UNITTEST_ASSERT(nullptr != changed.Value() && changed->Arity() == 2 &&
				!(*changed)[0]->DeriveHasSubquery() && (*changed)[1] == (*shared)[1]);
		}
		if (kind == 0)
		{
			outer->AddRef(); scalarValue->AddRef();
			CExpression *query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
				outer.Value(), scalarValue.Value());
			CAutoRef<CExpression> hidden(GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubqueryExists(mp), query));
			CAutoRef<CExpression> mixed(container({hidden.Value(), scalarValue.Value()}));
			CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
			GPOS_UNITTEST_ASSERT(match(mixed.Value(), model.Value()) && checker.FCheck(rule.Value(), model.Value()));
			CDSLInstantiator builder(mp);
			CAutoRef<CExpression> changed(builder.PexprInstantiateBinding(rule.Value(), dst, model.Value()));
			GPOS_UNITTEST_ASSERT(nullptr != changed.Value() && (*changed)[0] == hidden.Value() &&
				!(*changed)[1]->DeriveHasSubquery());
		}
		if (kind == 3)
		{
			CAutoRef<CExpression> altered(container({scalarValue.Value()}));
			CScalarAggFunc::PopConvert((*(*altered)[0])[0]->Pop())->SetIsDistinct(true);
			GPOS_UNITTEST_ASSERT(!matcher.FMatchExpression(src, altered.Value(), baseline.Value()));
		}
		// Data bindings alone do not authorize a Context path; reconstruction
		// requires the source occurrence witness established by the matcher.
		CAutoRef<CDSLModel> imported(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(imported->FBind(src, baseline->PvalLookup(src)));
		for (const CDSLSymbol *symbol : captures)
			GPOS_UNITTEST_ASSERT(imported->FBind(symbol, baseline->PvalLookup(symbol)));
		GPOS_UNITTEST_ASSERT(imported->FBind(output, baseline->PvalLookup(output)));
		CDSLInstantiator unauthorized(mp);
		GPOS_UNITTEST_ASSERT(nullptr == unauthorized.PexprInstantiateBinding(rule.Value(), dst, imported.Value()));
		if (!scalar)
		{
			baseline->PdrgpcrAttrs(output)->Replace(0, (*outerCols)[1]);
			GPOS_UNITTEST_ASSERT(!checker.FCheck(rule.Value(), baseline.Value()));
			baseline->PdrgpcrAttrs(output)->Replace(0, marker);
			GPOS_UNITTEST_ASSERT(checker.FCheck(rule.Value(), baseline.Value()));
			CAutoRef<CDSLModel> independent(GPOS_NEW(mp) CDSLModel(mp));
			GPOS_UNITTEST_ASSERT(match(original.Value(), independent.Value()) && checker.FCheck(rule.Value(), independent.Value()));
			GPOS_UNITTEST_ASSERT(marker != (*independent->PdrgpcrAttrs(output))[0]);
		}
		if (scalar || kind >= 6)
		{
			CAutoRef<CExpression> invalidValue(value(false));
			CAutoRef<CExpression> invalid(container({invalidValue.Value()}));
			CAutoRef<CDSLModel> probe(GPOS_NEW(mp) CDSLModel(mp));
			GPOS_UNITTEST_ASSERT(!match(invalid.Value(), probe.Value()));
			for (const CDSLSymbol *symbol : captures)
				GPOS_UNITTEST_ASSERT(nullptr == probe->PvalLookup(symbol));
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedOutputBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	const CHAR *rules[] = {
		GPOPT_DSL_EXPRESSION_DEFINED_ANY_RULE,
		GPOPT_DSL_EXPRESSION_DEFINED_ALL_RULE};
	// Constraint/container probes, not certified or registered rewrite rules.
	for (ULONG kind = 0; kind < GPOS_ARRAY_SIZE(rules); ++kind)
	{
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, rules[kind], nullptr, &error);
		if (nullptr == rule) { ok = false; GPOS_TRACE(error.GetBuffer()); continue; }
		const auto *symbols = (*rule->Pdrgpcon())[1]->Pdrgpsym();
		CColRefArray *outerCols = nullptr, *innerCols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("capture_outer", 2, &outerCols);
		CExpression *inner = fix.PexprLogicalGet("capture_inner", 1, &innerCols);
		// Use a pure empty input while keeping the selected column identity.
		innerCols->AddRef();
		inner->Release();
		inner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(
			mp, innerCols, GPOS_NEW(mp) IDatum2dArray(mp)));
		CExpression *source = PexprQuantified(mp, fix, kind == 1, inner,
			(*outerCols)[0], (*innerCols)[0]);
		CDSLModel *baseline = GPOS_NEW(mp) CDSLModel(mp);
		ok &= baseline->FBind((*symbols)[0], source);
		CDSLConstraintChecker checker(mp);
		const BOOL accepted = checker.FCheck(rule, baseline);
		ok &= accepted;
		if (!accepted) GPOS_TRACE_FORMAT("subquery probe baseline=%d", kind);
		if (accepted)
		{
			CRefCount *outputs[11] = {};
			for (ULONG slot = 1; slot < symbols->Size(); ++slot)
				outputs[slot] = baseline->PvalLookup((*symbols)[slot]);
			const BOOL repeated = checker.FCheck(rule, baseline);
			if (!repeated) GPOS_TRACE_FORMAT("subquery recheck rejected kind=%d", kind);
			ok &= repeated;
			for (ULONG slot = 1; slot < symbols->Size(); ++slot)
				ok &= outputs[slot] == baseline->PvalLookup((*symbols)[slot]);
		}
		for (ULONG slot = 1; accepted && slot < symbols->Size(); ++slot)
		{
			for (BOOL compatible : {false, true})
			{
				CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
				ok &= model->FBind((*symbols)[0], source);
				CRefCount *capture = baseline->PvalLookup((*symbols)[slot]);
				if (compatible) capture->AddRef();
				else switch ((*symbols)[slot]->Esymkind())
				{
					case EdslsymAttrs:
					{
						CColRefArray *columns = GPOS_NEW(mp) CColRefArray(mp);
						columns->Append((*outerCols)[1]); capture = columns; break;
					}
					case EdslsymTable: capture = outer; capture->AddRef(); break;
					default: capture = CUtils::PexprScalarConstBool(mp, false); break;
				}
				ok &= model->FBind((*symbols)[slot], capture);
				const BOOL checked = checker.FCheck(rule, model);
				if (checked != compatible)
					GPOS_TRACE_FORMAT("subquery output kind=%d slot=%d compatible=%d", kind, slot, compatible);
				ok &= checked == compatible && model->PvalLookup((*symbols)[slot]) == capture;
				if (checked)
				{
					ok &= checker.FCheck(rule, model);
				}
				else
				{
					ok &= !model->FDerivedBinding((*symbols)[1]);
					for (ULONG other = 1; other < symbols->Size(); ++other)
						if (other != slot) ok &= nullptr == model->PvalLookup((*symbols)[other]);
				}
				capture->Release(); model->Release();
			}
		}
		{
			// A correlated reference is not a selected output of the inner query.
			inner->AddRef();
			CExpression *invalid = PexprQuantified(mp, fix, kind == 1,
				inner, (*outerCols)[0], (*outerCols)[1]);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			ok &= model->FBind((*symbols)[0], invalid);
			const BOOL checked = checker.FCheck(rule, model);
			if (checked) GPOS_TRACE_FORMAT("invalid selected output accepted kind=%d", kind);
			ok &= !checked;
			for (ULONG slot = 1; slot < symbols->Size(); ++slot)
				ok &= nullptr == model->PvalLookup((*symbols)[slot]);
			invalid->Release(); model->Release();
		}
		baseline->Release(); source->Release(); outer->Release(); rule->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresScalarContextPaths()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CExpression *query = fix.PexprLogicalGet("context_inner", 1);
	CExpression *exists = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSubqueryExists(mp), query);
	exists->AddRef();
	CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
	children->Append(exists);
	children->Append(exists);
	CExpression *root = CUtils::PexprScalarBoolOp(mp, CScalarBoolOp::EboolopAnd, children);
	CExpression *replacement = CUtils::PexprScalarConstBool(mp, true);
	// Paths distinguish occurrences even when both children have one pointer.
	for (ULONG index : {0, 1})
	{
		GPOS_UNITTEST_ASSERT(CDSLExprListUtils::PexprAtScalarPath(root, {index}) == exists);
		CExpression *changed = CDSLExprListUtils::PexprReplaceAt(mp, root, {index}, replacement);
		GPOS_UNITTEST_ASSERT(nullptr != changed && (*changed)[index] == replacement);
		GPOS_UNITTEST_ASSERT((*changed)[1 - index] == exists && (*root)[index] == exists);
		CExpression *restored = CDSLExprListUtils::PexprReplaceAt(mp, changed, {index}, exists);
		GPOS_UNITTEST_ASSERT(nullptr != restored && restored->Matches(root));
		restored->Release(); changed->Release();
	}
	CExpression *wrongType = CUtils::PexprScalarConstInt4(mp, 1);
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprReplaceAt(mp, root, {0}, wrongType));
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprReplaceAt(mp, root, {2}, replacement));
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprAtScalarPath(root, {0, 0}));
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprReplaceAt(mp, root, {0, 0}, replacement));
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprAtScalarPath(query, {}));
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprReplaceAt(mp, root, {}, query));
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprReplaceAt(mp, root, {}, nullptr));
	CExpression *whole = CDSLExprListUtils::PexprReplaceAt(mp, root, {}, replacement);
	GPOS_UNITTEST_ASSERT(whole == replacement);
	whole->Release();
	// A scalar subquery's value carries the selected column's typmod, even
	// though CScalarSubquery inherits the default CScalar::TypeModifier().
	const IMDType *type = fix.Pmda()->PtMDType<IMDTypeInt4>();
	CColRef *selected = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(type, 42);
	CExpression *project = PexprProjectScalar(mp, query, selected,
		CUtils::PexprScalarConstInt4(mp, 1));
	CExpression *scalar = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSubquery(mp, selected, false, false), project);
	CExpression *ident = CUtils::PexprScalarIdent(mp, selected);
	CExpression *lowered = CDSLExprListUtils::PexprReplaceAt(mp, scalar, {}, ident);
	GPOS_UNITTEST_ASSERT(lowered == ident);
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprReplaceAt(mp, scalar, {}, wrongType));
	GPOS_UNITTEST_ASSERT(nullptr == CDSLExprListUtils::PexprReplaceAt(mp, ident, {}, wrongType));
	CExpression *raised = CDSLExprListUtils::PexprReplaceAt(mp, ident, {}, scalar);
	GPOS_UNITTEST_ASSERT(raised == scalar);
	GPOS_UNITTEST_ASSERT(CDSLPlanTemplate::Serialize(mp, scalar).find(
		"\"value_type\":\"0.23.1.0\",\"value_typmod\":42") != std::string::npos);
	// Exact typed capture and reconstruction must agree, including typmod.
	CDSLRule *item_rule = PruleParse(mp,
		"Compute<Item(n0,a0,e0) a1 s0>(Input<t0>)|"
		"Compute<Item(n0,a0,e0) a2 s1>(Input<t1>)|t1 := t0;a2 := a1;s1 := s0");
	CDSLRule *list_rule = PruleParse(mp,
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
		"t1 := t0;e1 := e0;a1 := a0;s1 := s0");
	GPOS_UNITTEST_ASSERT(nullptr != item_rule && nullptr != list_rule);
	for (INT modifier : {42, default_type_modifier})
	{
		CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(type, modifier);
		scalar->AddRef();
		CExpression *source = PexprProjectScalar(mp, query, output, scalar);
		// Whole-list captures retain their domain; only Item decomposes the
		// pair and promises exact typed reconstruction.
		GPOS_UNITTEST_ASSERT(CDSLExprListUtils::FComputeList((*source)[1]));
		{
			CDSLModel *list_model = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher list_matcher(mp, list_rule);
			GPOS_UNITTEST_ASSERT(list_matcher.FMatch(list_rule->PfragSrc()->PopRoot(), source, list_model));
			CDSLConstraintChecker checker(mp);
			GPOS_UNITTEST_ASSERT(checker.FCheck(list_rule, list_model));
			CDSLInstantiator inst(mp);
			CExpression *target = inst.PexprInstantiate(list_rule, list_model);
			GPOS_UNITTEST_ASSERT(nullptr != target &&
				CDSLMatchView::FSameCapturedExpression(source, target));
			target->Release(); list_model->Release();
		}
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, item_rule);
		const BOOL matched = matcher.FMatch(item_rule->PfragSrc()->PopRoot(), source, model);
		GPOS_UNITTEST_ASSERT(matched == (modifier == 42));
		if (!matched)
		{
			model->Release(); source->Release();
			continue;
		}
		CDSLConstraintChecker checker(mp);
		GPOS_UNITTEST_ASSERT(checker.FCheck(item_rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(item_rule, model);
		GPOS_UNITTEST_ASSERT(nullptr != target);
		if (nullptr != target)
		{
			GPOS_UNITTEST_ASSERT(CDSLMatchView::FSameCapturedExpression(source, target));
			GPOS_UNITTEST_ASSERT((*(*(*target)[1])[0])[0] == scalar);
			target->Release();
		}
		model->Release(); source->Release();
	}
	item_rule->Release();
	list_rule->Release();
	// Calls and quantified heads use the same value type, not the carrier's
	// default typmod. Test both operand positions and reject mismatched values.
	for (BOOL subquery_left : {false, true})
	{
		CExpression *left = subquery_left ? scalar : ident;
		CExpression *right = subquery_left ? ident : scalar;
		left->AddRef(); right->AddRef();
		CExpression *comparison = CUtils::PexprScalarCmp(mp, left, right, IMDType::EcmptEq);
		for (CExpression *argument : {ident, wrongType})
		{
			CExpressionArray *arguments = GPOS_NEW(mp) CExpressionArray(mp);
			argument->AddRef(); arguments->Append(argument);
			GPOS_UNITTEST_ASSERT(CDSLMatchView::FQuantifiedInputs(comparison, project,
				arguments, selected) == (argument == ident));
			argument->AddRef(); arguments->Append(argument);
			GPOS_UNITTEST_ASSERT(CDSLMatchView::FCallArgumentTypes(comparison,
				arguments) == (argument == ident));
			arguments->Release();
		}
		comparison->Release();
	}
	raised->Release(); lowered->Release(); ident->Release(); scalar->Release();
	// Arbitrary depth is structural, not an enumerated family of templates.
	std::vector<ULONG> path(64, 0);
	for (ULONG i = 0; i < path.size(); ++i)
		root = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopNot), root);
	path.push_back(1);
	CExpression *changed = CDSLExprListUtils::PexprReplaceAt(mp, root, path, replacement);
	GPOS_UNITTEST_ASSERT(nullptr != changed &&
		CDSLExprListUtils::PexprAtScalarPath(changed, path) == replacement &&
		CDSLExprListUtils::PexprAtScalarPath(root, path) == exists);
	changed->Release(); wrongType->Release(); replacement->Release(); root->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresScalarContextBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (const CHAR *text : {"Filter<ValueBool(n0) a0>(Input<t0>)|"
		"Filter<ValueBool(n3) a1>(Input<t1>)|t1 := t0;a1 := a0;"
		"Context(n1) := n0;BoolValue(p0) := n1;Not(p1) := p0;Not(p2) := p1;"
		"Exists(t2) := p2;n2 := BoolValue(p2);n3 := Context(n4,n2);n4 := n0",
		"Filter<p9 a0>(Input<t0>)|Filter<p10 a1>(Input<t1>)|t1 := t0;a1 := ScalarDeps(p10);"
		"Context(n1) := p9;BoolValue(p0) := n1;Not(p1) := p0;Not(p2) := p1;"
		"Exists(t2) := p2;n2 := BoolValue(p2);p10 := Context(p11,n2);p11 := p9"})
	{
		CDSLRule *rule = PruleParse(mp, text);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CExpression *query = fix.PexprLogicalGet("context_binding_inner", 1);
		CExpression *exists = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), query);
		exists->AddRef();
		CExpression *single = CUtils::PexprNegate(mp, exists);
		CExpression *twice = CUtils::PexprNegate(mp, CUtils::PexprNegate(mp, exists));
		twice->AddRef();
		CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
		children->Append(single); children->Append(twice); children->Append(twice);
		CExpression *root = CUtils::PexprScalarBoolOp(mp, CScalarBoolOp::EboolopAnd, children);
		CExpression *nested = root;
		for (ULONG i = 0; i < 32; ++i) nested = CUtils::PexprNegate(mp, nested);
		CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			fix.PexprLogicalGet("context_binding_outer", 1), nested);
		CDSLMatcher matcher(mp, rule);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(matcher.FMatchPredicate((*rule->PfragSrc()->PopRoot()->Pdrgpsym())[0], nested, model));
		std::string path_json;
		for (ULONG i = 0; i < 32; ++i) path_json += (i ? ",0" : "0");
		path_json += ",1";
		GPOS_UNITTEST_ASSERT(CDSLPlanTemplate::MatchedSourceBindings(rule, model).find(
			"\"scalar_context\":{\"encoding\":\"native_scalar_child_indices\",\"path\":[" +
			path_json + "]}") != std::string::npos);
		CDSLConstraintChecker checker(mp);
		GPOS_UNITTEST_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_UNITTEST_ASSERT(nullptr != target);
		CExpression *changed = CDSLExprListUtils::PexprAtScalarPath((*target)[1], std::vector<ULONG>(32, 0));
		GPOS_UNITTEST_ASSERT(nullptr != changed && (*changed)[0] == single && (*changed)[1] == exists &&
			(*changed)[2] == twice && (*root)[1] == twice);
		// An identical pattern below a relational child belongs to another query.
		source->AddRef();
		CExpression *hidden = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			fix.PexprLogicalGet("context_hidden_outer", 1),
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), source));
		CDSLModel *hiddenModel = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(!matcher.FMatch(rule->PfragSrc()->PopRoot(), hidden, hiddenModel));
		hiddenModel->Release(); hidden->Release();
		target->Release(); model->Release(); source->Release(); rule->Release();
	}
	// A same-typed scalar is not an occurrence witness; direction and arity
	// cannot be swapped to manufacture a source context on the target side.
	for (const CHAR *invalid : {
		"Filter<ValueBool(n0) a0>(Input<t0>)|Filter<ValueBool(n1) a1>(Input<t1>)|t1 := t0;a1 := a0;n1 := Context(n0,n0)",
		"Filter<ValueBool(n0) a0>(Input<t0>)|Filter<ValueBool(n1) a1>(Input<t1>)|t1 := t0;a1 := a0;n1 := Context(n0)",
		"Filter<ValueBool(n0) a0>(Input<t0>)|Filter<ValueBool(n1) a1>(Input<t1>)|t1 := t0;a1 := a0;Context(n2,n3) := n0;n1 := n2"})
		GPOS_UNITTEST_ASSERT(nullptr == PruleParse(mp, invalid));
	return GPOS_OK;
}

static GPOS_RESULT
EresSelectContextBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PruleParse(mp,
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
		"t1 := t0;a1 := a0;s1 := s0;Context(n0) := e0;BoolValue(p0) := n0;"
		"Not(p1) := p0;Not(p2) := p1;Exists(t2) := p2;n1 := BoolValue(p2);"
		"e3 := Context(e2,n1);e1 := e3;e2 := e0");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	CExpression *exists = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp),
		fix.PexprLogicalGet("list_context_inner", 1));
	exists->AddRef();
	CExpression *single = CUtils::PexprNegate(mp, exists);
	CExpression *twice = CUtils::PexprNegate(mp, CUtils::PexprNegate(mp, exists));
	CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
	for (CExpression *value : {single, twice, twice})
	{
		value->AddRef();
		CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
			fix.Pmda()->PtMDType<IMDTypeBool>(), default_type_modifier);
		items->Append(CUtils::PexprScalarProjectElement(mp, output, value));
	}
	single->Release(); twice->Release();
	CExpression *list = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items);
	CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp),
		fix.PexprLogicalGet("list_context_outer", 1), list);
	CDSLMatcher matcher(mp, rule);
	CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(rule, model));
	CDSLInstantiator inst(mp);
	CExpression *target = inst.PexprInstantiate(rule, model);
	GPOS_UNITTEST_ASSERT(nullptr != target);
	CExpression *changed = (*target)[1];
	GPOS_UNITTEST_ASSERT(3 == changed->Arity() && (*changed)[0] == (*list)[0] &&
		(*changed)[2] == (*list)[2] && (*(*changed)[1])[0] == exists && (*(*list)[1])[0] == twice);
	// Shared pointers in Items 1 and 2 still export the selected occurrence.
	GPOS_UNITTEST_ASSERT(CDSLPlanTemplate::MatchedSourceBindings(rule, model).find(
		"\"scalar_context\":{\"encoding\":\"native_scalar_child_indices\",\"path\":[1,0]}")
		!= std::string::npos);
	for (ULONG i = 0; i < 3; ++i)
		GPOS_UNITTEST_ASSERT(CScalarProjectElement::PopConvert((*changed)[i]->Pop())->Pcr() ==
			CScalarProjectElement::PopConvert((*list)[i]->Pop())->Pcr());
	target->Release(); model->Release(); source->Release(); rule->Release();
	for (const CHAR *invalid : {
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|t1 := t0;a1 := a0;s1 := s0;Context(n0) := e0;e1 := Context(n0,n0)",
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|t1 := t0;a1 := a0;s1 := s0;Context(n0) := e0;e1 := Context(e0,e0)",
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|t1 := t0;a1 := a0;s1 := s0;Context(n0) := e0;e1 := Context(e0,n0);Context(n9) := n8"})
		GPOS_UNITTEST_ASSERT(nullptr == PruleParse(mp, invalid));
	return GPOS_OK;
}

static GPOS_RESULT
EresMarkerSequenceReplay()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	const auto capture = [](ULONG kind, ULONG index) {
		const std::string pred = "p" + std::to_string(index);
		const std::string query = "t" + std::to_string(index + 2);
		std::string text = "BoolValue(" + pred + ") := n" + std::to_string(index * 3) + ";";
		if (kind == 0) return text + "Exists(" + query + ") := " + pred + ";";
		if (kind == 1) return text + "Not(p" + std::to_string(index + 4) + ") := " + pred +
			";Exists(" + query + ") := p" + std::to_string(index + 4) + ";";
		const std::string suffix = std::to_string(index);
		return text + (kind == 2 ? "Any" : "All") + "(c" + suffix + ",v" + suffix +
			",a" + std::to_string(index + 2) + "," + query + ") := " + pred + ";";
	};
	// Item positions encode the composition, independent of subquery-kind priority.
	for (ULONG first = 0; first < 4; ++first)
	for (ULONG second = 0; second < 4; ++second)
	{
		const std::string text =
			"Compute<e0 a0 s0>(Input<t0>)|Compute<e2 a1 s1>(Bind<n5 a10>(Bind<n2 a9>(Input<t1>)))|"
			"OutputAttrs(a4,t0);DepsDisjoint(e0,a9);DepsDisjoint(e0,a10);"
			"DepsDisjoint(a4,a9);DepsDisjoint(a4,a10);DepsDisjoint(a9,a10);"
			"t1 := t0;s1 := s0;Item(n0,a7,e3) := e0;Item(n3,a8,e5) := e3;" +
			capture(first, 0) + capture(second, 1) +
			"n2 := n0;n5 := n3;n1 := Column(a9);n4 := Column(a10);"
			"e4 := Item(n4,a8,e5);e2 := Item(n1,a7,e4);a1 := ScalarDeps(e2)";
		CDSLRule *rule = PruleParse(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *outerCols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("marker_chain_outer", 1, &outerCols);
		CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG kind : {first, second})
		{
			CColRefArray *innerCols = nullptr;
			CExpression *inner = fix.PexprLogicalGet("marker_chain_inner", 1, &innerCols);
			CExpression *subquery = kind >= 2
				? PexprQuantified(mp, fix, kind == 3, inner, (*outerCols)[0], (*innerCols)[0])
				: GPOS_NEW(mp) CExpression(mp, kind == 0
					? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryExists(mp))
					: static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp)), inner);
			CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
				fix.Pmda()->PtMDType<IMDTypeBool>(), default_type_modifier);
			items->Append(CUtils::PexprScalarProjectElement(mp, output, subquery));
		}
		CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp),
			outer, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLConstraintChecker checker(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model));
		CColRef *markers[2] = {};
		for (ULONG replay = 0; replay < 3; ++replay)
		{
			GPOS_UNITTEST_ASSERT(checker.FCheck(rule, model));
			CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
			GPOS_UNITTEST_ASSERT(nullptr != target && !(*target)[1]->DeriveHasSubquery());
			CColRef *firstMarker = (*CLogicalApply::PopConvert((*(*target)[0])[0]->Pop())->PdrgPcrInner())[0];
			CColRef *secondMarker = (*CLogicalApply::PopConvert((*target)[0]->Pop())->PdrgPcrInner())[0];
			GPOS_UNITTEST_ASSERT(firstMarker != secondMarker);
			if (replay == 0) { markers[0] = firstMarker; markers[1] = secondMarker; }
			else GPOS_UNITTEST_ASSERT(markers[0] == firstMarker && markers[1] == secondMarker);
			GPOS_UNITTEST_ASSERT(target->DeriveOutputColumns()->ContainsAll(source->DeriveOutputColumns()));
			GPOS_UNITTEST_ASSERT((*target)[0]->DeriveOutputColumns()->ContainsAll((*target)[1]->DeriveUsedColumns()));
			target->Release();
		}
		model->Release(); source->Release(); rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedSafety()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (BOOL all : {false, true})
	for (ULONG shape = 0; shape < 6; ++shape)
	{
		CColRefArray *outerCols = nullptr, *innerCols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("quantified_safety_outer", 1, &outerCols);
		CExpression *inner = fix.PexprLogicalGet("quantified_safety_inner", 1, &innerCols);
		if (1 == shape)
			inner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), inner);
		else if (2 == shape)
			inner = CUtils::PexprLimit(mp, inner, 0, 1);
		else if (5 == shape)
		{
			CColRefArray *nestedCols = nullptr;
			CExpression *nested = fix.PexprLogicalGet("quantified_safety_nested", 1, &nestedCols);
			CExpression *predicate = PexprQuantified(mp, fix, !all, nested,
				(*innerCols)[0], (*nestedCols)[0]);
			inner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), inner, predicate);
		}
		CExpression *quantified = PexprQuantified(mp, fix, all, inner, (*outerCols)[0], (*innerCols)[0]);
		if (3 == shape || 4 == shape)
		{
			(*quantified)[0]->AddRef();
			CExpression *argument = 3 == shape
				? CUtils::PexprScalarIdent(mp, (*outerCols)[0])
				: GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarFunc(mp,
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300),
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4_OID),
					default_type_modifier, GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("nullary")), 0, false));
			IMDId *comparison = GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral,
				3 == shape ? 100400 : GPDB_INT4_EQ_OP);
			CWStringConst *name = GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("="));
			COperator *op = all
				? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryAll(mp, comparison, name, (*innerCols)[0]))
				: GPOS_NEW(mp) CScalarSubqueryAny(mp, comparison, name, (*innerCols)[0]);
			CExpression *replacement = GPOS_NEW(mp) CExpression(mp, op, (*quantified)[0], argument);
			quantified->Release();
			quantified = replacement;
		}
		ok &= dslproperties::FQueryDemandInsensitive(quantified) == (0 == shape || 5 == shape);
		quantified->Release(); outer->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresQuantifiedCarrierDirection()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	for (BOOL correlated : {false, true})
	for (BOOL swapped : {false, true})
	for (BOOL equality : {false, true})
	{
		const std::string kind = all ? "All" : "Any";
		const std::string text = kind + "<p0 a0>(Input<t0>,Input<t1>)|" + kind +
			"<p1 a1>(Input<t2>,Input<t3>)|t2 := t0;t3 := t1;p1 := p0;a1 := a0";
		CAutoRef<CDSLRule> rule(PruleParse(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("quant_direction_left", 1, &lc);
		CExpression *right = fix.PexprLogicalGet("quant_direction_right", 2, &rc);
		// Use a non-first selected column and an asymmetric comparison as well
		// as equality. Swapping operands alone must not silently invert <.
		CAutoRef<CExpression> expected(CUtils::PexprScalarCmp(mp, (*lc)[0], (*rc)[1],
			equality ? IMDType::EcmptEq : IMDType::EcmptL));
		CExpression *on = CUtils::PexprScalarCmp(mp, swapped ? (*rc)[1] : (*lc)[0],
			swapped ? (*lc)[0] : (*rc)[1], equality ? IMDType::EcmptEq :
			(swapped ? IMDType::EcmptG : IMDType::EcmptL));
		if (all && !correlated)
		{
			CExpression *inverse = CDSLMatchView::PexprInverseComparison(mp, on);
			on->Release(); on = inverse;
		}
		CExpression *source = all
			? (correlated
				? CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApplyNotIn>(mp, left, right, (*rc)[1], COperator::EopScalarSubqueryAll, on)
				: CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApplyNotIn>(mp, left, right, (*rc)[1], COperator::EopScalarSubqueryAll, on))
			: (correlated
				? CUtils::PexprLogicalApply<CLogicalLeftSemiCorrelatedApplyIn>(mp, left, right, (*rc)[1], COperator::EopScalarSubqueryAny, on)
				: CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(mp, left, right, (*rc)[1], COperator::EopScalarSubqueryAny, on));
		CAutoRef<CExpression> ownedSource(source);
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(), source, model.Value()));
		GPOS_UNITTEST_ASSERT(model->PexprPred((*rule->PfragSrc()->PopRoot()->Pdrgpsym())[0])->Matches(expected.Value()));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
		CAutoRef<CExpression> target(CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(nullptr != target.Value());
		GPOS_UNITTEST_ASSERT(target->Pop()->Matches(source->Pop()));
		GPOS_UNITTEST_ASSERT((*target)[0] == left && (*target)[1] == right);
		CAutoRef<CExpression> logical(all && !correlated
			? CDSLMatchView::PexprInverseComparison(mp, (*target)[2]) : nullptr);
		GPOS_UNITTEST_ASSERT(expected->Matches(nullptr == logical.Value() ? (*target)[2] : logical.Value()));
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedConjunctionDemand()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	for (BOOL typed : {false, true})
	for (BOOL first : {false, true})
	for (ULONG unsafe = 0; unsafe < 5; ++unsafe)
	{
		const std::string kind = all ? "All" : "Any";
		const std::string text = kind + "<p0 a0>(Input<t0>,Input<t1>)|" + kind +
			"<p1 a1>(Input<t2>,Input<t3>)|" + (typed
			? "t2 := t0;t3 := t1;p1 := p0;a1 := a0"
			: "TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);AttrsEq(a1,a0)");
		CAutoRef<CDSLRule> rule(PruleParse(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("quant_demand_left", 1, &lc);
		CExpression *right = fix.PexprLogicalGet("quant_demand_right", 1, &rc);
		if (unsafe == 3) right = CUtils::PexprLimit(mp, right, 0, 1);
		if (unsafe == 4) right = CUtils::PexprAddProjection(mp, right, fix.PexprGenerateSeries((*rc)[0]));
		// Unknown-error immutable and volatile residuals cannot move before
		// ANY/ALL: their failures/call count may depend on quantified truth.
		CExpression *value = unsafe == 0 || unsafe >= 3 ? CUtils::PexprScalarIdent(mp, (*lc)[0])
			: GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarFunc(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300 +
					(unsafe == 1 ? IMDFunction::EfsImmutable : IMDFunction::EfsVolatile)),
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4_OID),
				default_type_modifier, GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("nullary")), 0, false));
		CExpression *residual = CUtils::PexprScalarCmp(mp, value, CUtils::PexprScalarConstInt4(mp, 7), IMDType::EcmptEq);
		CExpression *quantified = PexprQuantified(mp, fix, all, right, (*lc)[0], (*rc)[0]);
		CExpression *predicate = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd),
			first ? quantified : residual, first ? residual : quantified);
		CAutoRef<CExpression> source(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), left, predicate));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(), source.Value(), model.Value()) == (unsafe == 0));
		if (unsafe == 0)
		{
			GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
			CAutoRef<CExpression> target(CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
			GPOS_UNITTEST_ASSERT(nullptr != target.Value());
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == (*target)[0]->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT((*(*target)[0])[1]->Matches(residual));
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedProjectionInput()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	for (BOOL program : {false, true})
	for (ULONG carrier = 0; carrier < 3; ++carrier)
	for (ULONG shape = 0; shape < 4; ++shape)
	{
		const std::string kind = all ? "All" : "Any";
		const std::string text = kind + "<p0 a0>(Input<t0>,Proj<a1 s0" + (program ? " e0" : "") +
			">(Input<t1>))|" + kind + "<p1 a2>(Input<t2>,Proj<a3 s1" + (program ? " e1" : "") +
			">(Input<t3>))|t2 := t0;t3 := t1;p1 := p0;a2 := a0;a3 := a1;s1 := s0" +
			(program ? ";e1 := e0" : "");
		CAutoRef<CDSLRule> rule(PruleParse(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *lc = nullptr, *rc = nullptr;
		CAutoRef<CExpression> left(fix.PexprLogicalGet("quant_projection_left", 1, &lc));
		CAutoRef<CExpression> input(fix.PexprLogicalGet("quant_projection_right", 1, &rc));
		// An unselected Project can still expand/remove rows. A LIMIT also
		// makes its complete input, not just its selected output, observable.
		if (shape > 0)
			input = CUtils::PexprAddProjection(mp, input.Value(), shape == 1
				? CUtils::PexprScalarConstInt4(mp, 7) : fix.PexprGenerateSeries((*rc)[0]));
		if (shape == 3) input = CUtils::PexprLimit(mp, input.Value(), 0, 1);
		input->AddRef();
		left->AddRef();
		CExpression *source = nullptr;
		if (carrier == 0)
			source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), left.Value(),
				PexprQuantified(mp, fix, all, input.Value(), (*lc)[0], (*rc)[0]));
		else
		{
			CExpression *on = fix.PexprEqPred((*lc)[0], (*rc)[0]);
			if (all && carrier == 1)
			{
				CExpression *inverse = CDSLMatchView::PexprInverseComparison(mp, on);
				on->Release(); on = inverse;
			}
			if (all)
				source = carrier == 1
					? CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApplyNotIn>(mp, left.Value(), input.Value(), (*rc)[0], COperator::EopScalarSubqueryAll, on)
					: CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApplyNotIn>(mp, left.Value(), input.Value(), (*rc)[0], COperator::EopScalarSubqueryAll, on);
			else
				source = carrier == 1
					? CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(mp, left.Value(), input.Value(), (*rc)[0], COperator::EopScalarSubqueryAny, on)
					: CUtils::PexprLogicalApply<CLogicalLeftSemiCorrelatedApplyIn>(mp, left.Value(), input.Value(), (*rc)[0], COperator::EopScalarSubqueryAny, on);
		}
		CAutoRef<CExpression> ownedSource(source);
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(), source, model.Value()));
		// The selected-column shell must capture the original input, never
		// silently erase an unselected computation or its row multiplicity.
		const CDSLOp *projection = (*rule->PfragSrc()->PopRoot())[1];
		const CDSLSymbol *inner = (*(*projection)[0]->Pdrgpsym())[0];
		GPOS_UNITTEST_ASSERT(model->PexprTable(inner) == input.Value());
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
		CAutoRef<CExpression> target(CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(nullptr != target.Value());
		CExpression *right = (*target)[1];
		GPOS_UNITTEST_ASSERT(right->Matches(input.Value()) ||
			(COperator::EopLogicalProject == right->Pop()->Eopid() && (*right)[0]->Matches(input.Value())));
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedDistinctAggregate()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	for (ULONG shape = 0; shape < 11; ++shape)
	{
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("distinct_quant_left", 1, &lc);
		CExpression *input = fix.PexprLogicalGet("distinct_quant_right", 1, &rc);
		if (shape == 6)
			input = CUtils::PexprAddProjection(mp, input,
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarFunc(mp,
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300 + IMDFunction::EfsImmutable),
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4_OID),
					default_type_modifier, GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("nullary")), 0, false)));
		CColRef *value = fix.PcrCreateInt4("distinct_max");
		CColRefArray *keys = GPOS_NEW(mp) CColRefArray(mp);
		CExpression *aggregate = fix.PexprLogicalGbAgg(input, keys, value, (*rc)[0]);
		keys->Release();
		input->Release();
		CExpression *function = (*(*(*aggregate)[1])[0])[0];
		CScalarAggFunc::PopConvert(function->Pop())->SetIsDistinct(shape < 8);
		if (shape != 2)
			(*function)[EaggfuncIndexDistinct]->PdrgPexpr()->Append(
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSortGroupClause(mp,
					shape == 5 ? 1 : 0, shape == 3 || shape == 9 ? 97 : 96,
					shape == 4 ? 96 : (shape == 1 ? 521 : 97), false, true)));
		if (shape == 10)
			(*function)[EaggfuncIndexDistinct]->PdrgPexpr()->Append(
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSortGroupClause(mp, 0, 96, 97, false, true)));
		if (shape == 7)
			(*function)[EaggfuncIndexOrder]->PdrgPexpr()->Append(
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSortGroupClause(mp, 0, 96, 97, false, true)));
		CAutoRef<CExpression> source(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalSelect(mp), left, PexprQuantified(mp, fix, all, aggregate, (*lc)[0], value)));
		const std::string kind = all ? "All" : "Any";
		const std::string text = "Filter<" + kind + "(c0,Args(n0,Args()),a2,t1) a0>(Input<t0>)|" +
			kind + "<p1 a3>(Input<t2>,Input<t3>)|t2 := t0;t3 := t1;a3 := ScalarDeps(n0);"
			"n1 := Column(a2);v3 := Args();v2 := Args(n1,v3);v1 := Args(n0,v2);p1 := Compare(c0,v1)";
		CAutoRef<CDSLRule> rule(PruleParse(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		// Shape 8 is the native preprocessing result: flag cleared, original
		// DISTINCT comparison metadata retained in its inactive child slot.
		const BOOL safe = shape < 2 || shape == 8;
		GPOS_UNITTEST_ASSERT(dslproperties::FQueryDemandInsensitive(aggregate) == safe);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(), source.Value(), model.Value()) == safe);
		if (safe)
		{
			GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
			CAutoRef<CExpression> target(CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
			GPOS_UNITTEST_ASSERT(nullptr != target.Value() && (*target)[1] == aggregate);
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresLegacyMembershipProjectionDemand()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (ULONG kind = 0; kind < 3; ++kind)
	for (ULONG shape = 0; shape < 6; ++shape)
	{
		const std::string name = kind == 0 ? "InSubFilter" : kind == 1 ? "Any" : "All";
		const std::string text = name + (kind == 0 ? "<a0>" : "<p0 a0>") +
			"(Input<t0>,Proj<a1 s0>(Input<t1>))|" + name + (kind == 0 ? "<a2>" : "<p1 a2>") +
			"(Input<t2>,Proj<a3 s1>(Input<t3>))|TableEq(t2,t0);TableEq(t3,t1);"
			"AttrsEq(a2,a0);AttrsEq(a3,a1);SchemaEq(s1,s0)" + (kind == 0 ? "" : ";PredicateEq(p1,p0)");
		CAutoRef<CDSLRule> rule(PruleParse(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("legacy_quant_left", 1, &lc);
		CExpression *input = fix.PexprLogicalGet("legacy_quant_right", 1, &rc);
		CExpression *value;
		if (shape == 0 || shape >= 4)
			value = CUtils::PexprScalarConstInt4(mp, 7);
		else if (shape == 1)
			value = fix.PexprGenerateSeries((*rc)[0]);
		else
			value = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarFunc(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300 +
					(shape == 2 ? IMDFunction::EfsImmutable : IMDFunction::EfsVolatile)),
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4_OID),
				default_type_modifier, GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("nullary")), 0, false));
		input = CUtils::PexprAddProjection(mp, input, value);
		CColRef *selected = (*rc)[0];
		if (shape == 4)
		{
			selected = CScalarProjectElement::PopConvert((*(*input)[1])[0]->Pop())->Pcr();
			input = CUtils::PexprAddProjection(mp, input, CUtils::PexprScalarConstInt4(mp, 9));
		}
		if (shape == 5) selected = (*lc)[0];
		CAutoRef<CExpression> source(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			left, PexprQuantified(mp, fix, kind == 2, input, (*lc)[0], selected)));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(), source.Value(), model.Value()) == (shape == 0 || shape == 4));
		if (shape == 4)
		{
			auto *schema = model->PdrgpcrSchema((*(*rule->PfragSrc()->PopRoot())[1]->Pdrgpsym())[1]);
			GPOS_UNITTEST_ASSERT(schema && schema->Size() == 1 && (*schema)[0] == selected);
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresQuantifiedNormalizePreservesTest()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (auto origin : {COperator::EopScalarSubqueryAny,
						COperator::EopScalarSubqueryAll,
						COperator::EopScalarSubqueryExists})
	{
		CColRefArray *columns = nullptr;
		CExpression *left = fix.PexprLogicalGet("normalize_outer", 1);
		CExpression *right = fix.PexprLogicalGet("normalize_inner", 1, &columns);
		CExpression *test = fix.PexprEqConst((*columns)[0], 1);
		CAutoRef<CExpression> source(
			CUtils::PexprLogicalApply<CLogicalLeftOuterCorrelatedApply>(
				mp, left, right, (*columns)[0], origin, test));
		CAutoRef<CExpression> normalized(CNormalizer::PexprNormalize(mp, source.Value()));
		GPOS_UNITTEST_ASSERT(normalized->Pop()->Eopid() == source->Pop()->Eopid());
		if (origin == COperator::EopScalarSubqueryExists)
		{
			GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*normalized)[2]));
			GPOS_UNITTEST_ASSERT((*normalized)[1]->Pop()->Eopid() == COperator::EopLogicalSelect);
		}
		else
		{
			GPOS_UNITTEST_ASSERT((*normalized)[2]->Matches(test));
			GPOS_UNITTEST_ASSERT((*normalized)[1]->Matches(right));
		}
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresQuantifiedNormalizePreservesTest),
		GPOS_UNITTEST_FUNC(EresQuantifiedDistinctAggregate),
		GPOS_UNITTEST_FUNC(EresQuantifiedCarrierDirection),
		GPOS_UNITTEST_FUNC(EresQuantifiedConjunctionDemand),
		GPOS_UNITTEST_FUNC(EresQuantifiedProjectionInput),
		GPOS_UNITTEST_FUNC(EresLegacyMembershipProjectionDemand),
		GPOS_UNITTEST_FUNC(EresScalarContextPaths),
		GPOS_UNITTEST_FUNC(EresScalarContextBindings),
		GPOS_UNITTEST_FUNC(EresSelectContextBindings),
		GPOS_UNITTEST_FUNC(EresQuantifiedSafety),
		GPOS_UNITTEST_FUNC(EresSubqueryOutputBindings),
		GPOS_UNITTEST_FUNC(EresQuantifiedOutputBindings),
		GPOS_UNITTEST_FUNC(EresMarkerSequenceReplay),
		GPOS_UNITTEST_FUNC(EresSharedComparisonHead),
		GPOS_UNITTEST_FUNC(EresCapturedComparison),
		GPOS_UNITTEST_FUNC(EresComparisonOutcomeDomain),
		GPOS_UNITTEST_FUNC(EresQuantifiedInnerFilterRewrite),
		GPOS_UNITTEST_FUNC(EresRelationalToScalarQuantifier),
		GPOS_UNITTEST_FUNC(EresSharedScalarAndQuantifiedComparison),
		GPOS_UNITTEST_FUNC(EresQuantifiedInnerBooleanConstruction),
		GPOS_UNITTEST_FUNC(EresConstructedQuantifiedPredicate),
		GPOS_UNITTEST_FUNC(CDSLQuantifiedTest::EresUnittest_TypedQuantifiedBindings),
		GPOS_UNITTEST_FUNC(CDSLQuantifiedTest::EresUnittest_TypedScalarSubqueryBindings),
		GPOS_UNITTEST_FUNC(
			CDSLQuantifiedTest::EresUnittest_PreUnnestAnyDistinctDrop),
		GPOS_UNITTEST_FUNC(
			CDSLQuantifiedTest::EresUnittest_PreUnnestAllDistinctDrop),
		GPOS_UNITTEST_FUNC(
			CDSLQuantifiedTest::EresUnittest_PostUnnestAllRestoresPredicate),
		GPOS_UNITTEST_FUNC(CDSLQuantifiedTest::
			EresUnittest_PostUnnestCorrelatedPreservesCarrier),
		GPOS_UNITTEST_FUNC(CDSLQuantifiedTest::EresUnittest_PolarityIsolation),
		GPOS_UNITTEST_FUNC(
			CDSLQuantifiedTest::EresUnittest_ConstantOuterDependencies),
		GPOS_UNITTEST_FUNC(
			CDSLQuantifiedTest::EresUnittest_ExpressionDefinedQuantified),
		GPOS_UNITTEST_FUNC(
			CDSLQuantifiedTest::EresUnittest_PredicateRemapPreservesInput),
		GPOS_UNITTEST_FUNC(CDSLQuantifiedTest::
			EresUnittest_ExpressionDefinedProjectQuantified),
		GPOS_UNITTEST_FUNC(
			CDSLQuantifiedTest::EresUnittest_ExpressionDefinedScalarSubquery)};
	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_TypedQuantifiedBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	{
		const std::string quant = all ? "All" : "Any";
		const std::string source_pattern = "Filter<Not(Not(" + quant +
			"(c0,Args(n0,Args()),a8,t1))) a0>(Input<t0>)|";
		const std::string target_pattern = "Filter<" + quant +
			"(c1,Args(n0,Args()),a8,t3) a1>(Input<t2>)|t2 := t0;t3 := t1;a1 := a0;c1 := c0";
		CDSLRule *rule = PruleParse(mp, (source_pattern + target_pattern).c_str());
		GPOS_ASSERT(nullptr != rule);
		for (ULONG trial = 0; trial < 5; ++trial)
		{
			CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
			CExpression *outer = fix.PexprLogicalGet("typed_quant_outer", 1, &outer_cols);
			CExpression *query = fix.PexprLogicalGet("typed_quant_inner", trial == 2 ? 2 : 1, &inner_cols);
			if (trial == 1)
				query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), query,
					fix.PexprEqPred((*outer_cols)[0], (*inner_cols)[0]));
			if (trial == 3)
				query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), query);
			CExpression *quantified = PexprQuantified(mp, fix, all, query, (*outer_cols)[0], (*inner_cols)[trial == 2 ? 1 : 0]);
			if (trial == 4)
			{
				CColRef *selected = fix.PcrCreateInt4("scalar_selected");
				CColRefArray *grouping = GPOS_NEW(mp) CColRefArray(mp);
				CExpression *aggregate = fix.PexprLogicalGbAgg(query, grouping, selected, (*inner_cols)[0]);
				grouping->Release();
				CExpression *value = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, selected, false, false), aggregate);
				quantified->Pop()->AddRef(); query->AddRef();
				CExpression *nested = GPOS_NEW(mp) CExpression(mp, quantified->Pop(), query, value);
				quantified->Release(); quantified = nested;
			}
			CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), outer,
				CUtils::PexprNegate(mp, CUtils::PexprNegate(mp, quantified)));
			CDSLMatcher matcher(mp, rule);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
			GPOS_ASSERT(matched == (trial != 3));
			if (matched)
			{
				CDSLConstraintChecker checker(mp);
				GPOS_ASSERT(checker.FCheck(rule, model));
				CDSLInstantiator inst(mp);
				CExpression *target = inst.PexprInstantiate(rule, model);
				GPOS_ASSERT(nullptr != target &&
					CDSLMatchView::FSameCapturedExpression((*target)[1], quantified));
				GPOS_ASSERT((*(*target)[1])[0] == query && (*(*target)[1])[1] == (*quantified)[1]);
				// The target may retain extra columns, but may not lose Pcr().
				CExpressionArray *arguments = GPOS_NEW(mp) CExpressionArray(mp);
				(*quantified)[1]->AddRef();
				arguments->Append((*quantified)[1]);
				CExpression *head = CDSLQuantifiedMatcher::PexprComparison(mp, quantified);
				GPOS_ASSERT(!CDSLMatchView::FQuantifiedInputs(quantified, outer, arguments, CScalarSubqueryQuantified::PopConvert(quantified->Pop())->Pcr()));
				GPOS_ASSERT(!CDSLMatchView::FQuantifiedInputs(head, outer, arguments, CScalarSubqueryQuantified::PopConvert(quantified->Pop())->Pcr()));
				// Even an available output cannot be substituted at another type
				// or typmod into the source-resolved comparison signature.
				for (ULONG different = 0; different < 2; ++different)
				{
					const auto *type = different == 0 ? fix.Pmda()->PtMDType<IMDTypeBool>()
						: (*inner_cols)[0]->RetrieveType();
					CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(type,
						different == 0 ? default_type_modifier : 42);
					CExpression *value = different == 0 ? CUtils::PexprScalarConstBool(mp, true)
						: CUtils::PexprScalarIdent(mp, (*inner_cols)[0]);
					CExpression *project = PexprProjectScalar(mp, query, output, value);
					GPOS_ASSERT(!CDSLMatchView::FQuantifiedInputs(quantified, project, arguments, output));
					GPOS_ASSERT(!CDSLMatchView::FQuantifiedInputs(head, project, arguments, output));
					project->Release();
				}
				arguments->Release();
				head->Release();
				GPOS_ASSERT(source->DeriveOutputColumns()->Equals(target->DeriveOutputColumns()));
				std::string text, error;
				GPOS_ASSERT(CDSLPlanTemplate::FSlice(mp, source, "r", {"r/0"}, &text, &error));
				GPOS_ASSERT(trial == 4 || text.find(quant + "(c0,Args(Column(a2),Args()),a3,t1)") != std::string::npos);
				if (trial == 4)
				{
					// Capture/rebuilding a safe nested operand is valid, but an
					// Apply ON subplan is not supported by physical translation.
					const std::string lowering = source_pattern + quant +
						"<p1 a3>(Input<t2>,Input<t3>)|t2 := t0;t3 := t1;"
						"a3 := ScalarDeps(n0);n1 := Column(a8);v0 := Args();"
						"v1 := Args(n1,v0);v2 := Args(n0,v1);p1 := Compare(c0,v2)";
					CDSLRule *lower = PruleParse(mp, lowering.c_str());
					GPOS_UNITTEST_ASSERT(nullptr != lower);
					CDSLModel *captured = GPOS_NEW(mp) CDSLModel(mp);
					GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, lower).FMatch(lower->PfragSrc()->PopRoot(), source, captured));
					GPOS_UNITTEST_ASSERT(checker.FCheck(lower, captured));
					CDSLInstantiator lowerInst(mp);
					GPOS_UNITTEST_ASSERT(nullptr == lowerInst.PexprInstantiate(lower, captured));
					captured->Release(); lower->Release();
				}
				target->Release();
			}
			model->Release();
			source->Release();
		}
		rule->Release();
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_TypedScalarSubqueryBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PruleParse(mp,
		"Compute<Item(BoolValue(ValueBool(Subquery(a0,t1))),a1,e0) a2 s0>(Input<t0>)|"
		"Compute<Item(BoolValue(Not(Not(ValueBool(Subquery(a3,t3))))),a1,e0) a4 s1>(Input<t2>)|"
		"t2 := t0;t3 := t1;a3 := a0;a4 := a2;s1 := s0");
	GPOS_ASSERT(nullptr != rule);
	CDSLRule *call_rule = PruleParse(mp,
		"Compute<Item(Call(h0,Args(Subquery(a0,t1),Args(Case(p0,n0,n1),Args()))),a1,e0) a2 s0>(Input<t0>)|"
		"Compute<Item(Call(h0,Args(Subquery(a3,t3),Args(Case(Not(Not(p0)),n0,n1),Args()))),a1,e0) a4 s1>(Input<t2>)|"
		"t2 := t0;t3 := t1;a3 := a0;a4 := a2;s1 := s0");
	CDSLRule *opaque_rule = PruleParse(mp,
		"Compute<Item(Call(h0,v0),a1,e0) a2 s0>(Input<t0>)|"
		"Compute<Item(Call(h0,v0),a1,e0) a4 s1>(Input<t2>)|t2 := t0;a4 := a2;s1 := s0");
	GPOS_ASSERT(nullptr != call_rule && nullptr != opaque_rule);
	const auto *bool_type = COptCtxt::PoctxtFromTLS()->Pmda()->PtMDType<IMDTypeBool>();
	for (ULONG trial = 0; trial < 12; ++trial)
	{
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("typed_scalar_outer", 1, &outer_cols);
		CExpression *input = fix.PexprLogicalGet("typed_scalar_inner", 2, &inner_cols);
		CColRef *selected = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(bool_type, default_type_modifier);
		CExpression *query = PexprProjectScalar(mp, input, selected,
			fix.PexprEqPred((*inner_cols)[0], trial == 1 ? (*outer_cols)[0] : (*inner_cols)[1]));
		input->Release();
		const BOOL call = trial == 5 || trial == 6;
		if (call) selected = (*inner_cols)[1];
		if (trial == 2)
			query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), query);
		if (trial == 7) query = CUtils::PexprLimit(mp, query, 0, 1);
		if (trial == 8)
			query = CUtils::PexprAddProjection(mp, query, fix.PexprGenerateSeries((*inner_cols)[0]));
		if (trial == 9 || trial == 10)
			query = CUtils::PexprAddProjection(mp, query,
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarFunc(mp,
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300 +
						(trial == 9 ? IMDFunction::EfsImmutable : IMDFunction::EfsVolatile)),
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT4_OID),
					default_type_modifier, GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("nullary")), 0, false)));
		if (trial == 11)
			selected = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(bool_type, default_type_modifier);
		// Capture is structural, not a safety certificate. The complete query
		// below remains the very same object after the scalar rewrite.
		if (trial == 2 || (trial >= 7 && trial <= 10))
			GPOS_ASSERT(!dslproperties::FQueryDemandInsensitive(query));
		CExpression *subquery = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubquery(mp, selected, trial == 3, trial == 4), query);
		CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(bool_type, default_type_modifier);
		CExpression *scalar = subquery;
		if (call)
		{
			IMDId *type = fix.Pmda()->PtMDType<IMDTypeInt4>()->MDId();
			type->AddRef();
			CExpression *argument = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIf(mp, type),
				CUtils::PexprScalarConstBool(mp, true), CUtils::PexprScalarConstInt4(mp, 7),
				CUtils::PexprScalarConstInt4(mp, 9));
			scalar = CUtils::PexprScalarCmp(mp, subquery, argument, IMDType::EcmptEq);
		}
		CExpression *source = PexprProjectScalar(mp, outer, output, scalar);
		CDSLRule *active_rule = trial == 6 ? opaque_rule : trial == 5 ? call_rule : rule;
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, active_rule);
		const BOOL matched = matcher.FMatch(active_rule->PfragSrc()->PopRoot(), source, model);
		GPOS_ASSERT(matched == (trial != 3 && trial != 4 && trial != 11));
		if (matched)
		{
			CDSLConstraintChecker checker(mp);
			GPOS_ASSERT(checker.FCheck(active_rule, model));
			CDSLInstantiator inst(mp);
			CExpression *target = inst.PexprInstantiate(active_rule, model);
			GPOS_ASSERT(nullptr != target);
			CExpression *value = (*(*(*target)[1])[0])[0];
			CExpression *rebuilt = call ? (*value)[0] : (*(*value)[0])[0];
			GPOS_ASSERT(rebuilt->Pop()->Matches(subquery->Pop()) && (*rebuilt)[0] == query);
			if (trial == 6)
				GPOS_ASSERT(value->Matches(scalar));
			GPOS_ASSERT(source->DeriveOutputColumns()->Equals(target->DeriveOutputColumns()));
			std::string text, error;
			GPOS_ASSERT(CDSLPlanTemplate::FSlice(mp, source, "r", {"r/0"}, &text, &error));
			GPOS_ASSERT(text.find("Subquery(") != std::string::npos);
			target->Release();
		}
		model->Release();
		source->Release();
		outer->Release();
	}
	call_rule->Release();
	opaque_rule->Release();
	rule->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_PreUnnestAnyDistinctDrop()
{
	return EresPreUnnest(false);
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_PreUnnestAllDistinctDrop()
{
	return EresPreUnnest(true);
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_PostUnnestAllRestoresPredicate()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("post_all_outer", 1, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("post_all_inner", 1, &pdrgpcrInner);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInner)[0]);
	CExpression *pexprDistinct =
		fix.PexprLogicalGbAgg(pexprInnerGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();
	CExpression *pexprViolation = CUtils::PexprScalarCmp(
		mp, CUtils::PexprScalarIdent(mp, (*pdrgpcrOuter)[0]),
		CUtils::PexprScalarIdent(mp, (*pdrgpcrInner)[0]),
		IMDType::EcmptNEq);
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApplyNotIn>(
			mp, pexprOuter, pexprDistinct, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAll, pexprViolation);
	CDSLRule *prule =
		PruleParse(mp, GPOPT_DSL_ALL_DISTINCT_DROP_RULE);
	GPOS_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								 pmodel));
	CExpression *pexprBound = pmodel->PexprPred(
		(*prule->PfragSrc()->PopRoot()->Pdrgpsym())[0]);
	GPOS_ASSERT(nullptr != pexprBound);
	GPOS_ASSERT(IMDType::EcmptEq ==
		CScalarCmp::PopConvert(pexprBound->Pop())->ParseCmpType());
	CDSLConstraintChecker checker(mp);
	GPOS_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_ASSERT(nullptr != pexprTarget);
	GPOS_ASSERT(COperator::EopLogicalLeftAntiSemiApplyNotIn ==
				pexprTarget->Pop()->Eopid());
	GPOS_ASSERT(IMDType::EcmptNEq ==
		CScalarCmp::PopConvert((*pexprTarget)[2]->Pop())->ParseCmpType());
	GPOS_ASSERT((*pexprTarget)[1] == pexprInnerGet);

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_PostUnnestCorrelatedPreservesCarrier()
{
	for (ULONG ulAll = 0; ulAll < 2; ulAll++)
	{
		const BOOL fAll = 0 != ulAll;
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		CColRefArray *pdrgpcrOuter = nullptr;
		CExpression *pexprOuter = fix.PexprLogicalGet(
			fAll ? "corr_all_outer" : "corr_any_outer", 1,
			&pdrgpcrOuter);
		CColRefArray *pdrgpcrInner = nullptr;
		CExpression *pexprInnerGet = fix.PexprLogicalGet(
			fAll ? "corr_all_inner" : "corr_any_inner", 1,
			&pdrgpcrInner);
		CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
		pdrgpcrGroup->Append((*pdrgpcrInner)[0]);
		CExpression *pexprDistinct =
			fix.PexprLogicalGbAgg(pexprInnerGet, pdrgpcrGroup);
		pdrgpcrGroup->Release();
		CExpression *pexprPred = CUtils::PexprScalarCmp(
			mp, CUtils::PexprScalarIdent(mp, (*pdrgpcrOuter)[0]),
			CUtils::PexprScalarIdent(mp, (*pdrgpcrInner)[0]),
			fAll ? IMDType::EcmptNEq : IMDType::EcmptEq);
		CExpression *pexprSource = fAll
			? CUtils::PexprLogicalApply<
				  CLogicalLeftAntiSemiCorrelatedApplyNotIn>(
				  mp, pexprOuter, pexprDistinct, (*pdrgpcrInner)[0],
				  COperator::EopScalarSubqueryAll, pexprPred)
			: CUtils::PexprLogicalApply<CLogicalLeftSemiCorrelatedApplyIn>(
				  mp, pexprOuter, pexprDistinct, (*pdrgpcrInner)[0],
				  COperator::EopScalarSubqueryAny, pexprPred);
		CDSLRule *prule = PruleParse(
			mp, fAll ? GPOPT_DSL_ALL_DISTINCT_DROP_RULE
					 : GPOPT_DSL_ANY_DISTINCT_DROP_RULE);
		GPOS_ASSERT(nullptr != prule);
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		GPOS_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
									 pmodel));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(prule, pmodel));
		CDSLInstantiator instantiator(mp);
		CExpression *pexprTarget =
			instantiator.PexprInstantiate(prule, pmodel);
		GPOS_ASSERT(nullptr != pexprTarget);
		GPOS_ASSERT((fAll
					 ? COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn
					 : COperator::EopLogicalLeftSemiCorrelatedApplyIn) ==
					pexprTarget->Pop()->Eopid());
		GPOS_ASSERT((*pexprTarget)[1] == pexprInnerGet);

		pexprTarget->Release();
		pmodel->Release();
		prule->Release();
		pexprSource->Release();
		pexprInnerGet->Release();
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_PolarityIsolation()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CExpression *pexprInnerGet = nullptr;
	CExpression *pexprAny =
		PexprPreUnnest(mp, fix, false, &pexprInnerGet);
	CDSLRule *pruleAll =
		PruleParse(mp, GPOPT_DSL_ALL_DISTINCT_DROP_RULE);
	GPOS_ASSERT(nullptr != pruleAll);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, pruleAll);
	GPOS_ASSERT(!matcher.FMatch(pruleAll->PfragSrc()->PopRoot(), pexprAny,
								  pmodel));
	pmodel->Release();
	pruleAll->Release();
	pexprAny->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_ConstantOuterDependencies()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("constant_any_outer", 1, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("constant_any_inner", 1, &pdrgpcrInner);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInner)[0]);
	CExpression *pexprDistinct =
		fix.PexprLogicalGbAgg(pexprInnerGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();

	// Reuse the fixture's equality metadata, but the actual outer operand is a
	// constant and therefore binds a legitimate empty dependency vector.
	CExpression *pexprEq =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CScalarCmp *popEq = CScalarCmp::PopConvert(pexprEq->Pop());
	IMDId *pmdidEq = popEq->MdIdOp();
	pmdidEq->AddRef();
	CWStringConst *pstrEq =
		GPOS_NEW(mp) CWStringConst(mp, popEq->Pstr()->GetBuffer());
	pexprEq->Release();
	CExpression *pexprAny = GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CScalarSubqueryAny(mp, pmdidEq, pstrEq,
										 (*pdrgpcrInner)[0]),
		pexprDistinct, CUtils::PexprScalarConstInt4(mp, 7));
	CExpression *pexprSource = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter, pexprAny);
	CDSLRule *prule =
		PruleParse(mp, GPOPT_DSL_ANY_DISTINCT_DROP_RULE);
	GPOS_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								 pmodel));
	CColRefArray *pdrgpcrBound = pmodel->PdrgpcrAttrs(
		(*prule->PfragSrc()->PopRoot()->Pdrgpsym())[1]);
	GPOS_ASSERT(nullptr != pdrgpcrBound && 0 == pdrgpcrBound->Size());
	CDSLConstraintChecker checker(mp);
	GPOS_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_ASSERT(nullptr != pexprTarget);
	GPOS_ASSERT(COperator::EopLogicalLeftSemiApplyIn ==
				pexprTarget->Pop()->Eopid());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_ExpressionDefinedQuantified()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (ULONG ul = 0; ul < 18; ul++)
	{
		const BOOL fAll = 0 != ul % 2;
		// An assertion requires its child's guaranteed bound, not its own
		// output bound. Even a bounded child must be checked for errors.
		const BOOL demandSensitive = (4 <= ul && ul < 6) ||
			(8 <= ul && ul < 10) || ul >= 14;
		CExpression *pexprInnerGet = nullptr;
		CExpression *pexprSource =
			PexprPreUnnest(mp, fix, fAll, &pexprInnerGet);
		if (ul < 2 || ul >= 4)
		{
			CExpression *predicate = (*pexprSource)[1];
			CExpression *query = ul < 2 || (4 <= ul && ul < 6) || ul >= 16
				? pexprInnerGet : (*predicate)[0];
			query->AddRef();
			if (ul >= 10 && ul < 16)
			{
				CColRefArray *columns = GPOS_NEW(mp) CColRefArray(mp);
				columns->Append((*CLogicalGbAgg::PopConvert(query->Pop())->Pdrgpcr())[0]);
				IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
				for (ULONG i = 0; i < (ul - 10) / 2; ++i)
				{
					IDatumArray *row = GPOS_NEW(mp) IDatumArray(mp);
					CExpression *value = CUtils::PexprScalarConstInt4(mp, 1);
					IDatum *datum = CScalarConst::PopConvert(value->Pop())->GetDatum();
					datum->AddRef();
					row->Append(datum);
					value->Release();
					rows->Append(row);
				}
				query->Release();
				query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp),
					GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, rows)));
			}
			else if (ul >= 16)
			{
				query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp),
					GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
						GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), query),
						CUtils::PexprScalarConstBool(mp, false)));
			}
			else if (ul >= 4 && ul < 6)
				query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), query);
			else if (ul >= 6)
			{
				CExpression *aggregate = fix.PexprLogicalGbAgg((*query)[0],
					CLogicalGbAgg::PopConvert(query->Pop())->Pdrgpcr(), fix.PcrCreateInt4("agg_value"));
				if (ul >= 8)
					CScalarAggFunc::PopConvert((*(*(*aggregate)[1])[0])[0]->Pop())->SetIsDistinct(true);
				query->Release();
				query = aggregate;
			}
			predicate->Pop()->AddRef();
			(*predicate)[1]->AddRef();
			CExpression *wrapped = GPOS_NEW(mp) CExpression(mp, predicate->Pop(), query, (*predicate)[1]);
			(*pexprSource)[0]->AddRef();
			CExpression *source = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalSelect(mp), (*pexprSource)[0], wrapped);
			pexprSource->Release();
			pexprSource = source;
		}
		CDSLRule *prule = PruleParse(
			mp, fAll ? GPOPT_DSL_EXPRESSION_DEFINED_ALL_RULE
					 : GPOPT_DSL_EXPRESSION_DEFINED_ANY_RULE);
		GPOS_ASSERT(nullptr != prule);
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp);
		GPOS_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								   pmodel));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(prule, pmodel));
		// Extraction must accept an existing identical capture, including a
		// separately allocated comparison/vector, and never overwrite a conflict.
		ok &= checker.FCheck(prule, pmodel);
		const CDSLSymbolArray *symbols = (*prule->Pdrgpcon())[1]->Pdrgpsym();
		for (ULONG variant = 0; variant < 6; ++variant)
		{
			CDSLModel *bound = GPOS_NEW(mp) CDSLModel(mp);
			ok &= matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, bound);
			const ULONG slot = 1 + variant % 3;
			const BOOL compatible = variant < 3;
			CRefCount *capture = nullptr;
			if (1 == slot)
				capture = compatible
					? CDSLQuantifiedMatcher::PexprComparison(mp, (*pexprSource)[1])
					: CUtils::PexprScalarConstBool(mp, true);
			else if (2 == slot)
			{
				CColRefArray *columns = GPOS_NEW(mp) CColRefArray(mp);
				if (compatible)
					columns->AppendArray(pmodel->PdrgpcrAttrs((*symbols)[2]));
				capture = columns;
			}
			else
			{
				capture = compatible ? (*(*pexprSource)[1])[0] : (*pexprSource)[0];
				capture->AddRef();
			}
			ok &= bound->FBind((*symbols)[slot], capture);
			const BOOL accepted = checker.FCheck(prule, bound);
			if (accepted != compatible)
				GPOS_TRACE_FORMAT("quantified capture all=%d variant=%d accepted=%d", fAll, variant, accepted);
			ok &= accepted == compatible && bound->PvalLookup((*symbols)[slot]) == capture;
			if (accepted)
				ok &= checker.FCheck(prule, bound);
			else
				for (ULONG other = 1; other <= 3; ++other)
					if (other != slot) ok &= nullptr == bound->PvalLookup((*symbols)[other]);
			capture->Release();
			bound->Release();
		}
		CDSLInstantiator instantiator(mp);
		CExpression *pexprTarget =
			instantiator.PexprInstantiate(prule, pmodel);
		GPOS_ASSERT(nullptr != pexprTarget);
		// PredicateAny/All exposes the complete relational operand as Input.
		// Re-normalizing that input would detach a split aggregate from Memo.
		GPOS_ASSERT((*pexprTarget)[1] == (*(*pexprSource)[1])[0]);
		GPOS_ASSERT((fAll ? COperator::EopLogicalLeftAntiSemiApplyNotIn
						   : COperator::EopLogicalLeftSemiApplyIn) ==
					pexprTarget->Pop()->Eopid());
		GPOS_ASSERT((fAll ? COperator::EopScalarSubqueryAll
						   : COperator::EopScalarSubqueryAny) ==
					CLogicalApply::PopConvert(pexprTarget->Pop())->EopidOriginSubq());

		// The typed bridge agrees on its admitted domain, but its native-demand
		// guard is narrower. Do not delete the compatibility rule on proof alone.
		const std::string kind = fAll ? "All" : "Any";
		const std::string text = "Filter<" + kind + "(c0,Args(n0,Args()),a2,t1) a0>(Input<t0>)|" +
			kind + "<p1 a3>(Input<t2>,Input<t3>)|t2 := t0;t3 := t1;a3 := ScalarDeps(n0);"
			"n1 := Column(a2);v3 := Args();v2 := Args(n1,v3);v1 := Args(n0,v2);p1 := Compare(c0,v1)";
		CDSLRule *typed = PruleParse(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != typed);
		CDSLModel *typedModel = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), pexprSource, typedModel);
		GPOS_UNITTEST_ASSERT(matched == !demandSensitive);
		if (matched)
		{
			GPOS_UNITTEST_ASSERT(checker.FCheck(typed, typedModel));
			CDSLInstantiator typedInst(mp);
			CExpression *target = typedInst.PexprInstantiate(typed, typedModel);
			GPOS_UNITTEST_ASSERT(nullptr != target && target->Matches(pexprTarget));
			GPOS_UNITTEST_ASSERT((*target)[1] == (*(*pexprSource)[1])[0]);
			target->Release();
		}
		typedModel->Release();
		typed->Release();

		pexprTarget->Release();
		pmodel->Release();
		prule->Release();
		pexprSource->Release();
		pexprInnerGet->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_PredicateRemapPreservesInput()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL all : {false, true})
	{
		CColRefArray *leftCols = nullptr, *rightCols = nullptr, *innerCols = nullptr;
		CExpression *left = fix.PexprLogicalGet("remap_left", 1, &leftCols);
		CExpression *right = fix.PexprLogicalGet("remap_right", 1, &rightCols);
		CExpression *inner = fix.PexprLogicalGet("remap_inner", 1, &innerCols);
		CExpression *eq = fix.PexprEqPred((*leftCols)[0], (*rightCols)[0]);
		CExpression *join = fix.PexprLogicalInnerJoin(left, right, eq);
		CExpression *predicate = PexprQuantified(
			mp, fix, all, inner, (*rightCols)[0], (*innerCols)[0]);
		CExpression *source = fix.PexprLogicalSelect(join, predicate);
		CDSLRule *rule = PruleParse(mp,
			"Filter<p0 a2>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|"
			"Filter<p1 a5>(InnerJoin<a3 a4>(Input<t2>,Input<t3>))|"
			"AttrsEq(a1,a2);AttrsSub(a0,t0);AttrsSub(a1,t1);"
			"AttrsSub(a2,t1);AttrsSub(a5,t0);TableEq(t2,t0);TableEq(t3,t1);"
			"AttrsEq(a3,a0);AttrsEq(a4,a1);AttrsEq(a5,a0);PredicateEq(p1,p0)");
		GPOS_ASSERT(nullptr != rule);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		GPOS_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator instantiator(mp);
		CExpression *target = instantiator.PexprInstantiate(rule, model);
		GPOS_ASSERT(nullptr != target);
		GPOS_ASSERT((*(*target)[1])[0] == inner);
		GPOS_ASSERT((*(*target)[1])[1]->Matches((*eq)[0]));
		target->Release();
		model->Release();
		rule->Release();
		source->Release();
		predicate->Release();
		join->Release();
		eq->Release();
		left->Release();
		right->Release();
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_ExpressionDefinedProjectQuantified()
{
	for (ULONG ul = 0; ul < 4; ul++)
	{
		const BOOL fAll = 0 != (ul & 1);
		const BOOL enclosing = 0 != (ul & 2);
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		CColRefArray *pdrgpcrOuter = nullptr;
		CExpression *pexprOuter = fix.PexprLogicalGet(
			fAll ? "project_all_outer" : "project_any_outer", 1,
			&pdrgpcrOuter);
		CColRefArray *pdrgpcrInner = nullptr;
		CExpression *pexprInner = fix.PexprLogicalGet(
			fAll ? "project_all_inner" : "project_any_inner", 1,
			&pdrgpcrInner);
		CExpression *pexprSubquery = PexprQuantified(
			mp, fix, fAll, pexprInner,
			enclosing ? fix.PcrCreateInt4("enclosing_comparison") : (*pdrgpcrOuter)[0],
			(*pdrgpcrInner)[0]);
		const IMDTypeBool *pmdtypebool =
			COptCtxt::PoctxtFromTLS()->Pmda()->PtMDType<IMDTypeBool>();
		CColRef *pcrOutput = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
			pmdtypebool, default_type_modifier);
		CExpression *pexprSource = PexprProjectScalar(
			mp, pexprOuter, pcrOutput, pexprSubquery);
		CDSLRule *prule = PruleParse(mp,
			fAll ? GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_ALL_RULE
				 : GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_ANY_RULE);
		GPOS_ASSERT(nullptr != prule);
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(matcher.FMatch(
			prule->PfragSrc()->PopRoot(), pexprSource, pmodel));
		GPOS_ASSERT(checker.FCheck(prule, pmodel));
		CDSLInstantiator instantiator(mp);
		CExpression *pexprTarget =
			instantiator.PexprInstantiate(prule, pmodel);
		GPOS_ASSERT(nullptr != pexprTarget);
		CExpression *pexprApply = (*pexprTarget)[0];
		GPOS_ASSERT(COperator::EopLogicalProject ==
					pexprTarget->Pop()->Eopid());
		GPOS_ASSERT(COperator::EopLogicalLeftOuterCorrelatedApply ==
					pexprApply->Pop()->Eopid());
		GPOS_ASSERT((fAll ? COperator::EopScalarSubqueryAll
						   : COperator::EopScalarSubqueryAny) ==
			CLogicalApply::PopConvert(pexprApply->Pop())->EopidOriginSubq());
		GPOS_ASSERT(COperator::EopScalarCmp == (*pexprApply)[2]->Pop()->Eopid());
		GPOS_ASSERT(!(*pexprTarget)[1]->DeriveHasSubquery());
		GPOS_UNITTEST_ASSERT(pexprTarget->DeriveOuterReferences()->Equals(
			pexprSource->DeriveOuterReferences()));
		GPOS_UNITTEST_ASSERT(pmodel->PcrsSourceOuter()->Size() == (enclosing ? 1 : 0));
		// Scalar bindings suffice for local inputs but cannot authorize parameters.
		CDSLModel *unscoped = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(pmodel->FCopyExpressionBindingsTo(unscoped));
		CDSLInstantiator unscoped_instantiator(mp);
		CExpression *unscoped_target = unscoped_instantiator.PexprInstantiate(prule, unscoped);
		GPOS_UNITTEST_ASSERT((nullptr == unscoped_target) == enclosing);
		CRefCount::SafeRelease(unscoped_target);
		unscoped->Release();
		CExpression *other_left = fix.PexprLogicalGet("different_left", 1);
		CColRefArray *deps_left = nullptr, *deps_right = nullptr;
		const BOOL scopes_valid = CDSLJoinMatcher::FDerivePredicateDependencies(
			mp, (*pexprApply)[2], other_left, (*pexprApply)[1],
			&deps_left, &deps_right, pmodel->PcrsSourceOuter());
		// A missing local column cannot be relabeled as an enclosing parameter.
		GPOS_UNITTEST_ASSERT(scopes_valid == enclosing);
		deps_left->Release();
		deps_right->Release();
		other_left->Release();

		// This carrier computes a boolean over all inner rows. Treating it as
		// an ordinary LeftApply would permit decorrelation to a row-wise LOJ.
		CDSLRule *pruleRowApply = PruleParse(mp,
			"LeftApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"
			"LeftJoin<p1 a3 a4>(Input<t2>,Input<t3>)|"
			"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);"
			"AttrsEq(a3,a0);AttrsEq(a4,a1);AttrsEmpty(a2)");
		GPOS_ASSERT(nullptr != pruleRowApply);
		CDSLModel *pmodelRowApply = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(!CDSLMatcher(mp, pruleRowApply).FMatch(
			pruleRowApply->PfragSrc()->PopRoot(), pexprApply, pmodelRowApply));
		pmodelRowApply->Release();
		pruleRowApply->Release();

		pexprTarget->Release();
		pmodel->Release();
		prule->Release();
		pexprSource->Release();
		pexprOuter->Release();
	}

	// A quantified comparison may itself contain a quantified subquery. Lower
	// the deepest node first so the generated Apply predicate is subquery-free.
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("nested_quant_outer", 1, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInnerAll = nullptr;
	CExpression *pexprInnerAllRel =
		fix.PexprLogicalGet("nested_all_inner", 1, &pdrgpcrInnerAll);
	CExpression *pexprInnerAll = PexprQuantified(
		mp, fix, true, pexprInnerAllRel, (*pdrgpcrOuter)[0],
		(*pdrgpcrInnerAll)[0]);
	CColRefArray *pdrgpcrOuterAny = nullptr;
	CExpression *pexprOuterAnyRel =
		fix.PexprLogicalGet("nested_any_inner", 1, &pdrgpcrOuterAny);
	CExpression *pexprEq =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrOuterAny)[0]);
	CScalarCmp *popEq = CScalarCmp::PopConvert(pexprEq->Pop());
	IMDId *pmdidEq = popEq->MdIdOp();
	pmdidEq->AddRef();
	CWStringConst *pstrEq =
		GPOS_NEW(mp) CWStringConst(mp, popEq->Pstr()->GetBuffer());
	pexprEq->Release();
	CExpression *pexprOuterAny = GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CScalarSubqueryAny(
			mp, pmdidEq, pstrEq, (*pdrgpcrOuterAny)[0]),
		pexprOuterAnyRel, pexprInnerAll);
	const IMDTypeBool *pmdtypebool =
		COptCtxt::PoctxtFromTLS()->Pmda()->PtMDType<IMDTypeBool>();
	CColRef *pcrOutput = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
		pmdtypebool, default_type_modifier);
	CExpression *pexprSource =
		PexprProjectScalar(mp, pexprOuter, pcrOutput, pexprOuterAny);
	CDSLRule *prule =
		PruleParse(mp, GPOPT_DSL_EXPRESSION_DEFINED_PROJECT_ALL_RULE);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	GPOS_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
								 pmodel));
	GPOS_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_ASSERT(nullptr != pexprTarget);
	CExpression *pexprApply = (*pexprTarget)[0];
	GPOS_ASSERT(COperator::EopScalarSubqueryAll ==
		CLogicalApply::PopConvert(pexprApply->Pop())->EopidOriginSubq());
	GPOS_ASSERT(!(*pexprApply)[2]->DeriveHasSubquery());
	GPOS_ASSERT((*pexprTarget)[1]->DeriveHasSubquery());

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprOuter->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLQuantifiedTest::EresUnittest_ExpressionDefinedScalarSubquery()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (ULONG shape = 0; shape < 4; ++shape)
	{
		CColRefArray *pdrgpcrOuter = nullptr;
		CExpression *pexprOuter =
			fix.PexprLogicalGet("scalar_outer", 1, &pdrgpcrOuter);
		CColRefArray *pdrgpcrInner = nullptr;
		CExpression *pexprInner =
			fix.PexprLogicalGet("scalar_inner", 1, &pdrgpcrInner);
		CColRef *selected = (*pdrgpcrInner)[0];
		if (shape == 1)
		{
			CColRefArray *keys = GPOS_NEW(mp) CColRefArray(mp);
			CColRef *result = fix.PcrCreateInt4("scalar_max");
			CExpression *aggregate = fix.PexprLogicalGbAgg(pexprInner, keys, result, selected);
			keys->Release();
			pexprInner->Release();
			pexprInner = aggregate;
			selected = result;
		}
		else if (shape == 2)
			pexprInner = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalMaxOneRow(mp), pexprInner);
		else if (shape == 3)
		{
			auto *columns = GPOS_NEW(mp) CColRefArray(mp);
			columns->Append(selected);
			columns->Append((*pdrgpcrOuter)[0]);
			pexprInner->Release();
			pexprInner = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalConstTableGet(mp, columns,
					GPOS_NEW(mp) IDatum2dArray(mp)));
		}
		CExpression *pexprSubquery = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarSubquery(
				mp, selected, false, false),
			pexprInner);
		CExpression *pexprPredicate = CUtils::PexprScalarCmp(
			mp, (*pdrgpcrOuter)[0], pexprSubquery, IMDType::EcmptEq);
		CExpression *pexprSource = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter, pexprPredicate);
		CDSLRule *prule =
			PruleParse(mp, GPOPT_DSL_EXPRESSION_DEFINED_SCALAR_RULE);
		GPOS_ASSERT(nullptr != prule);
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		GPOS_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
									 pmodel));
		CDSLConstraintChecker checker(mp);
		GPOS_ASSERT(checker.FCheck(prule, pmodel));
		CDSLInstantiator instantiator(mp);
		CExpression *pexprTarget =
			instantiator.PexprInstantiate(prule, pmodel);
		if (shape == 3)
		{
			// The selected value is fresh, but a hidden RHS output aliases the input.
			GPOS_UNITTEST_ASSERT(nullptr == pexprTarget);
			pmodel->Release(); prule->Release(); pexprSource->Release();
			continue;
		}
		GPOS_ASSERT(nullptr != pexprTarget);
		GPOS_ASSERT(COperator::EopLogicalSelect == pexprTarget->Pop()->Eopid());
		CExpression *apply = (*pexprTarget)[0];
		GPOS_ASSERT((shape == 1 ? COperator::EopLogicalLeftOuterApply :
			COperator::EopLogicalLeftOuterCorrelatedApply) == apply->Pop()->Eopid());
		GPOS_ASSERT(COperator::EopScalarSubquery ==
			CLogicalApply::PopConvert(apply->Pop())->EopidOriginSubq());
		GPOS_ASSERT(pexprInner == (*apply)[1]);
		GPOS_ASSERT(COperator::EopScalarCmp == (*pexprTarget)[1]->Pop()->Eopid());
		GPOS_ASSERT(!(*pexprTarget)[1]->DeriveHasSubquery());

		// A binding must retain the selected query column and query value kind.
		for (BOOL wrong_column : {false, true})
		{
			std::string text = GPOPT_DSL_EXPRESSION_DEFINED_SCALAR_RULE;
			const std::string before = wrong_column ? "a3 := a2" : "n2 := n0";
			text.replace(text.find(before), before.size(),
				wrong_column ? "a3 := a0" : "n2 := Column(a2)");
			CDSLRule *invalid = PruleParse(mp, text.c_str());
			GPOS_ASSERT(nullptr != invalid);
			CDSLMatcher invalid_matcher(mp, invalid);
			CDSLModel *invalid_model = GPOS_NEW(mp) CDSLModel(mp);
			GPOS_ASSERT(invalid_matcher.FMatch(invalid->PfragSrc()->PopRoot(),
				pexprSource, invalid_model));
			GPOS_ASSERT(checker.FCheck(invalid, invalid_model));
			CDSLInstantiator invalid_instantiator(mp);
			GPOS_ASSERT(nullptr == invalid_instantiator.PexprInstantiate(invalid, invalid_model));
			invalid_model->Release();
			invalid->Release();
		}
		GPOS_ASSERT(nullptr == PruleParse(mp,
			"Bind<n0 a0>(Input<t0>)|Input<t1>|t1 := t0"));
		pexprTarget->Release();
		pmodel->Release();
		prule->Release();
		pexprSource->Release();
	}
	for (ULONG kind = 0; kind < 4; ++kind)
	for (ULONG scope = 0; scope < 4; ++scope)
	{
		const BOOL correlated = 1 == scope || 2 == scope;
		const BOOL negated = 1 == kind;
		const BOOL quantified = 2 <= kind;
		CExpression *outer = fix.PexprLogicalGet("exists_bind_outer", 1);
		CExpression *inner = fix.PexprLogicalGet("exists_bind_inner", 1);
		if (correlated) inner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			inner, fix.PexprEqPred(2 == scope ? fix.PcrCreateInt4("enclosing_bind_parameter") :
				outer->DeriveOutputColumns()->PcrFirst(), inner->DeriveOutputColumns()->PcrFirst()));
		if (3 == scope)
		{
			auto *columns = GPOS_NEW(mp) CColRefArray(mp);
			columns->Append(inner->DeriveOutputColumns()->PcrFirst());
			columns->Append(outer->DeriveOutputColumns()->PcrFirst());
			inner->Release();
			inner = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalConstTableGet(mp, columns,
					GPOS_NEW(mp) IDatum2dArray(mp)));
		}
		CExpression *value = quantified
			? PexprQuantified(mp, fix, 3 == kind, inner,
				outer->DeriveOutputColumns()->PcrFirst(), inner->DeriveOutputColumns()->PcrFirst())
			: GPOS_NEW(mp) CExpression(mp, negated
				? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
				: static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryExists(mp)), inner);
		COperator *op = value->Pop();
		CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), outer, value);
		std::string text = "Filter<p0 a0 a5>(Input<t0>)|Filter<p1 a1>(Bind<n2 a3>(Input<t1>))|"
			"t1 := t0;Context(n0) := p0;BoolValue(p2) := n0;";
		text += quantified ? (3 == kind ? "All(c0,v0,a2,t2) := p2;" : "Any(c0,v0,a2,t2) := p2;")
			: negated ? "Not(p3) := p2;Exists(t2) := p3;" : "Exists(t2) := p2;";
		text += "n2 := n0;n1 := Column(a3);p1 := Context(p0,n1);a1 := ScalarDeps(p1)";
		for (BOOL duplicate : {false, true})
		{
			std::string invalid = text;
			const std::string before = duplicate ? "Bind<n2 a3>(Input<t1>)" : "n2 := n0";
			invalid.replace(invalid.find(before), before.size(), duplicate
				? "Bind<n2 a3>(Bind<n2 a3>(Input<t1>))" : "n2 := Column(a3)");
			GPOS_UNITTEST_ASSERT(nullptr == PruleParse(mp, invalid.c_str()));
		}
		CDSLRule *rule = PruleParse(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model));
		CDSLInstantiator instantiator(mp);
		CExpression *target = instantiator.PexprInstantiate(rule, model);
		if (3 == scope && quantified)
		{
			GPOS_UNITTEST_ASSERT(nullptr == target);
			model->Release(); rule->Release(); source->Release();
			continue;
		}
		GPOS_UNITTEST_ASSERT(nullptr != target);
		CExpression *apply = (*target)[0];
		GPOS_UNITTEST_ASSERT(((correlated || quantified) ? COperator::EopLogicalLeftOuterCorrelatedApply :
			COperator::EopLogicalLeftOuterApply) == apply->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(CLogicalApply::PopConvert(apply->Pop())->EopidOriginSubq() ==
			((correlated || quantified) ? op->Eopid() : COperator::EopScalarSubquery));
		const auto *result = CLogicalApply::PopConvert(apply->Pop())->PdrgPcrInner();
		GPOS_UNITTEST_ASSERT((quantified ? 2 : 1) == result->Size() && !outer->DeriveOutputColumns()->FMember((*result)[0]));
		GPOS_UNITTEST_ASSERT((*target)[1]->DeriveUsedColumns()->FMember((*result)[0]));
		GPOS_UNITTEST_ASSERT(!(*target)[1]->DeriveHasSubquery());
		// Copying values preserves local bindings, but grants no enclosing scope.
		CDSLModel *unscoped = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(model->FCopyExpressionBindingsTo(unscoped));
		CDSLInstantiator unscoped_instantiator(mp);
		CExpression *unscoped_target = unscoped_instantiator.PexprInstantiate(rule, unscoped);
		GPOS_UNITTEST_ASSERT((nullptr == unscoped_target) == (2 == scope));
		CRefCount::SafeRelease(unscoped_target);
		unscoped->Release();
		// Force construction during a metadata check, then instantiate separately.
		std::string checked = text + ";AttrsNonEmpty(a3);DepsDisjoint(p0,a3)";
		CDSLRule *checked_rule = PruleParse(mp, checked.c_str());
		CDSLModel *checked_model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(nullptr != checked_rule &&
			CDSLMatcher(mp, checked_rule).FMatch(checked_rule->PfragSrc()->PopRoot(), source, checked_model));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(checked_rule, checked_model));
		CDSLInstantiator checked_instantiator(mp);
		CExpression *checked_target = checked_instantiator.PexprInstantiate(checked_rule, checked_model);
		GPOS_UNITTEST_ASSERT(nullptr != checked_target && !(*checked_target)[1]->DeriveHasSubquery());
		checked_target->Release(); checked_model->Release(); checked_rule->Release();
		target->Release(); model->Release(); rule->Release(); source->Release();
	}
	return GPOS_OK;
}

// EOF
