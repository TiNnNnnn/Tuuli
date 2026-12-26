//---------------------------------------------------------------------------
//	MONSOON DSL Union tests
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLUnionTest.h"

#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/common/CAutoRef.h"
#include <string>

#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/CUtils.h"
#include "gpopt/base/CKeyCollection.h"
#include "gpopt/base/CCTEInfo.h"
#include "gpopt/base/CReqdPropRelational.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLPlanTemplate.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/dsl/CDSLRulePrefixIndex.h"
#include "gpopt/dsl/CDSLRewriteDecision.h"
#include "gpopt/engine/CEngine.h"
#include "gpopt/search/CBinding.h"
#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/operators/CLogicalCTEConsumer.h"
#include "gpopt/operators/CLogicalCTEProducer.h"
#include "gpopt/operators/CLogicalGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CLogicalUnion.h"
#include "gpopt/operators/CLogicalUnionAll.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CLogicalIntersect.h"
#include "gpopt/operators/CLogicalIntersectAll.h"
#include "gpopt/operators/CLogicalDifference.h"
#include "gpopt/operators/CLogicalDifferenceAll.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CPhysicalUnion.h"
#include "gpopt/operators/CPhysicalSetOp.h"
#include "gpopt/xforms/CXformImplementSetOp.h"
#include "gpopt/xforms/CXformUnion2UnionAll.h"
#include "gpopt/xforms/CXformSimplifyGbAgg.h"
#include "gpopt/xforms/CXformUtils.h"
#include "gpopt/xforms/CXformPushGbBelowUnion.h"
#include "gpopt/xforms/CXformPushGbBelowUnionAll.h"
#include "gpos/io/COstreamString.h"
#include "naucrates/dxl/CDXLUtils.h"
#include "naucrates/dxl/operators/CDXLPhysicalSetOp.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/xforms/CXformImplementUnion.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

#define GPOPT_DSL_UNION_IDENTITY_RULE                                  \
	"Union(Input<t0>,Input<t1>)|Union(Input<t2>,Input<t3>)|"            \
	"TableEq(t2,t0);TableEq(t3,t1)"

#define GPOPT_DSL_SHARED_UNION_RULE                                    \
	"Input<t0>|Union<a0 s0>(Input<t1>,Input<t2>)|"                     \
	"TableEq(t1,t0);TableEq(t2,t0);OutputAttrs(a0,t0);"                \
	"SchemaFromAttrs(s0,a0);TableShared(t1,t2)"

#define GPOPT_DSL_INLINE_CTE_CONSUMER_RULE \
	"CTEConsumer<t0>|Input<t1>|t1 := t0"

#define GPOPT_DSL_UNION_SWAP_RULE                                      \
	"Union(Input<t0>,Input<t1>)|Union(Input<t2>,Input<t3>)|"            \
	"TableEq(t2,t1);TableEq(t3,t0)"

#define GPOPT_DSL_UNION_DISTINCT_RULE                                  \
	"Union*(Input<t0>,Input<t1>)|Union*(Input<t2>,Input<t3>)|"          \
	"TableEq(t2,t0);TableEq(t3,t1)"

static constexpr const CHAR *unionDedupRule =
	"Union*<a0 s0 a1 a2>(Input<t0>,Input<t1>)|"
	"Proj*<a3 s1>(Union<a4 s2 a5 a6>(Input<t2>,Input<t3>))|"
	"t2 := t0;t3 := t1;a3 := a0;s1 := s0;a4 := a0;s2 := s0;a5 := a1;a6 := a2";

#define GPOPT_DSL_UNION_OUTPUT_DEDUP_RULE                              \
	"Union*<a0 s0>(Input<t0>,Input<t1>)|"                             \
	"Proj*<a1 s1>(Union<a2 s2>(Input<t2>,Input<t3>))|"                \
	"t2 := t0;t3 := t1;a1 := a0;s1 := s0;"                            \
	"a2 := a0;s2 := s0"

#define GPOPT_DSL_PUSH_DEDUP_BELOW_UNION_ALL_RULE                      \
	"Union*<a0 s0 a4 a5>(Input<t0>,Input<t1>)|"                       \
	"Union*<a1 s1 a2 a3>(Proj*<a2 s2>(Input<t2>),"                    \
	"Proj*<a3 s3>(Input<t3>))|"                                       \
	"t2 := t0;t3 := t1;a1 := a0;s1 := s0;"                            \
	"a2 := a4;a3 := a5;SchemaFromAttrs(s2,a2);SchemaFromAttrs(s3,a3)"

#define GPOPT_DSL_PUSH_GROUPING_BELOW_UNION_RULE                       \
	"Proj*<a0 s0>(Union*<a1 s1 a10 a11>(Input<t0>,Input<t1>))|"         \
	"Union*<a2 s2 a12 a13>(Proj*<a3 s3>(Input<t2>),"                    \
	"Proj*<a4 s4>(Input<t3>))|"                                        \
	"AttrsSub(a0,a1);AttrsSub(a0,s1);t2 := t0;t3 := t1;"                \
	"a2 := a0;s2 := s0;a3 := a0;s3 := s0;a4 := a0;s4 := s0;"          \
	"a12 := a0;a13 := a0"

#define GPOPT_DSL_PUSH_GROUPING_BELOW_UNION_ALL_RULE                   \
	"Proj*<a0 s0>(Union<a1 s1 a10 a11>(Input<t0>,Input<t1>))|"          \
	"Union*<a2 s2 a12 a13>(Proj*<a3 s3>(Input<t2>),"                    \
	"Proj*<a4 s4>(Input<t3>))|"                                        \
	"AttrsSub(a0,a1);AttrsSub(a0,s1);t2 := t0;t3 := t1;"                \
	"a2 := a0;s2 := s0;a3 := a0;s3 := s0;a4 := a0;s4 := s0;"          \
	"a12 := a0;a13 := a0"

#define GPOPT_DSL_JOIN_UNION_DISTRIBUTION_RULE                         \
	"InnerJoin<a0 a1 a2 s0>(Union(Input<t0>,Input<t1>),Input<t2>)|"    \
	"Union<a7 s1>(InnerJoin<a3 a4>(Input<t3>,Input<t4>),"              \
	"InnerJoin<a5 a6>(Input<t5>,Input<t6>))|"                          \
	"AttrsSub(a0,t0);AttrsSub(a1,t2);t3 := t0;t5 := t1;"              \
	"t4 := t2;t6 := t2;a3 := a0;a5 := a0;"                           \
	"a4 := a1;a6 := a1;a7 := a2;s1 := s0"

#define GPOPT_DSL_LEFT_JOIN_UNION_DISTRIBUTION_RULE                    \
	"LeftJoin<a0 a1 a2 s0>(Union(Input<t0>,Input<t1>),Input<t2>)|"     \
	"Union<a7 s1>(LeftJoin<a3 a4>(Input<t3>,Input<t4>),"               \
	"LeftJoin<a5 a6>(Input<t5>,Input<t6>))|"                           \
	"AttrsSub(a0,t0);AttrsSub(a1,t2);t3 := t0;t5 := t1;"              \
	"t4 := t2;t6 := t2;a3 := a0;a5 := a0;"                           \
	"a4 := a1;a6 := a1;a7 := a2;s1 := s0"

// MONSOON/dataset/rules/rules.els.reduced.txt:1215, unchanged.
#define GPOPT_DSL_UNION_CORPUS_PROJ_RULE                               \
	"Union(Proj<a0 s0>(Input<t0>),Proj<a1 s1>(Input<t1>))|"            \
	"Union(Proj<a2 s2>(Input<t2>),Proj<a3 s3>(Input<t3>))|"            \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);TableEq(t2,t0);TableEq(t3,t1);"   \
	"AttrsEq(a2,a0);AttrsEq(a3,a1);SchemaEq(s2,s0);SchemaEq(s3,s1)"

// MONSOON/dataset/rules/rules.els.reduced.txt:70, unchanged.
#define GPOPT_DSL_UNION_CORPUS_DEDUP_RULE                              \
	"Union(Proj*<a0 s0>(Input<t0>),Proj*<a1 s1>(Input<t1>))|"          \
	"Union(Proj*<a2 s2>(Input<t2>),Proj*<a3 s3>(Input<t3>))|"          \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);TableEq(t2,t0);TableEq(t3,t1);"   \
	"AttrsEq(a2,a0);AttrsEq(a3,a1);SchemaEq(s2,s0);SchemaEq(s3,s1)"

static CDSLRule *
PdslruleParseLocal(CMemoryPool *mp, const CHAR *szDsl, EDslSyntax syntax = EDslSyntax::V2)
{
	CWStringDynamic strErr(mp);
	return CDSLRuleParser::PdslruleParse(mp, szDsl, "EQ", &strErr, syntax);
}

static CColRefArray *
PdrgpcrCopy(CMemoryPool *mp, CColRefArray *pdrgpcr)
{
	CColRefArray *pdrgpcrCopy = GPOS_NEW(mp) CColRefArray(mp);
	for (ULONG ul = 0; ul < pdrgpcr->Size(); ul++)
	{
		pdrgpcrCopy->Append((*pdrgpcr)[ul]);
	}
	return pdrgpcrCopy;
}

static BOOL
FOutputContains(CExpression *pexpr, CColRefArray *pdrgpcr)
{
	CColRefSet *pcrsOutput = pexpr->DeriveOutputColumns();
	for (ULONG ul = 0; ul < pdrgpcr->Size(); ul++)
	{
		if (!pcrsOutput->FMember((*pdrgpcr)[ul]))
		{
			return false;
		}
	}
	return true;
}

static CExpression *
PexprSetOpById(CMemoryPool *mp, COperator::EOperatorId eopid,
			   CExpression *pexprLeft,
			   CColRefArray *pdrgpcrLeft, CExpression *pexprRight,
			   CColRefArray *pdrgpcrRight, CColRefArray *output = nullptr)
{
	GPOS_UNITTEST_ASSERT(pdrgpcrLeft->Size() == pdrgpcrRight->Size());
	CColRefArray *pdrgpcrOutput = PdrgpcrCopy(mp, nullptr == output ? pdrgpcrLeft : output);
	CColRef2dArray *pdrgpdrgpcrInput = GPOS_NEW(mp) CColRef2dArray(mp);
	pdrgpdrgpcrInput->Append(PdrgpcrCopy(mp, pdrgpcrLeft));
	pdrgpdrgpcrInput->Append(PdrgpcrCopy(mp, pdrgpcrRight));
	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	pexprLeft->AddRef();
	pexprRight->AddRef();
	pdrgpexpr->Append(pexprLeft);
	pdrgpexpr->Append(pexprRight);
	COperator *pop = nullptr;
	switch (eopid)
	{
		case COperator::EopLogicalUnion:
			pop = GPOS_NEW(mp)
				CLogicalUnion(mp, pdrgpcrOutput, pdrgpdrgpcrInput);
			break;
		case COperator::EopLogicalUnionAll:
			pop = GPOS_NEW(mp)
				CLogicalUnionAll(mp, pdrgpcrOutput, pdrgpdrgpcrInput);
			break;
		case COperator::EopLogicalIntersect:
			pop = GPOS_NEW(mp)
				CLogicalIntersect(mp, pdrgpcrOutput, pdrgpdrgpcrInput);
			break;
		case COperator::EopLogicalIntersectAll:
			pop = GPOS_NEW(mp)
				CLogicalIntersectAll(mp, pdrgpcrOutput, pdrgpdrgpcrInput);
			break;
		case COperator::EopLogicalDifference:
			pop = GPOS_NEW(mp)
				CLogicalDifference(mp, pdrgpcrOutput, pdrgpdrgpcrInput);
			break;
		case COperator::EopLogicalDifferenceAll:
			pop = GPOS_NEW(mp)
				CLogicalDifferenceAll(mp, pdrgpcrOutput, pdrgpdrgpcrInput);
			break;
		default:
			GPOS_UNITTEST_ASSERT(!"unsupported test set operation");
	}
	return GPOS_NEW(mp) CExpression(mp, pop, pdrgpexpr);
}

static CExpression *
PexprSetOp(CMemoryPool *mp, BOOL fDistinct, CExpression *pexprLeft,
			   CColRefArray *pdrgpcrLeft, CExpression *pexprRight,
			   CColRefArray *pdrgpcrRight)
{
	return PexprSetOpById(
		mp, fDistinct ? COperator::EopLogicalUnion
						  : COperator::EopLogicalUnionAll,
		pexprLeft, pdrgpcrLeft, pexprRight, pdrgpcrRight);
}

static void
BuildTwoGetUnion(CDSLTestFixture &fix, BOOL fDistinct,
				 CExpression **ppLeft, CExpression **ppRight,
				 CExpression **ppUnion)
{
	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	*ppLeft = fix.PexprLogicalGet("union_left", 2, &pdrgpcrLeft);
	*ppRight = fix.PexprLogicalGet("union_right", 2, &pdrgpcrRight);
	*ppUnion = PexprSetOp(fix.Pmp(), fDistinct, *ppLeft, pdrgpcrLeft,
						  *ppRight, pdrgpcrRight);
}

static GPOS_RESULT
EresGroupingSubsetPushesBelowUnion(BOOL fDistinct, const CHAR *szRule)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, szRule);
	CExpression *pexprLeft = nullptr, *pexprRight = nullptr,
				*pexprUnion = nullptr;
	BuildTwoGetUnion(fix, fDistinct, &pexprLeft, &pexprRight, &pexprUnion);
	CLogicalSetOp *popUnion = CLogicalSetOp::PopConvert(pexprUnion->Pop());
	CColRefArray *pdrgpcrSubset = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrSubset->Append((*popUnion->PdrgpcrOutput())[0]);
	CExpression *pexprSource =
		fix.PexprLogicalGbAgg(pexprUnion, pdrgpcrSubset);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	const BOOL fMatched = matcher.FMatch(
		prule->PfragSrc()->PopRoot(), pexprSource, pmodel);
	GPOS_UNITTEST_ASSERT(fMatched);
	const BOOL fConstraints = fMatched && checker.FCheck(prule, pmodel);
	GPOS_UNITTEST_ASSERT(fConstraints);
	if (fConstraints)
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
		CExpression *pexprTargetUnion = pexprTarget;
		while (2 == pexprTargetUnion->Arity() &&
			   (COperator::EopLogicalProject ==
					pexprTargetUnion->Pop()->Eopid() ||
				COperator::EopLogicalSelect ==
					pexprTargetUnion->Pop()->Eopid()))
		{
			pexprTargetUnion = (*pexprTargetUnion)[0];
		}
		if (COperator::EopLogicalUnion ==
				pexprTargetUnion->Pop()->Eopid() &&
			2 == pexprTargetUnion->Arity() &&
			COperator::EopLogicalGbAgg ==
				(*pexprTargetUnion)[0]->Pop()->Eopid() &&
			COperator::EopLogicalGbAgg ==
				(*pexprTargetUnion)[1]->Pop()->Eopid())
		{
			CLogicalSetOp *popTarget =
				CLogicalSetOp::PopConvert(pexprTargetUnion->Pop());
			CLogicalGbAgg *popLeftDedup =
				CLogicalGbAgg::PopConvert((*pexprTargetUnion)[0]->Pop());
			CLogicalGbAgg *popRightDedup =
				CLogicalGbAgg::PopConvert((*pexprTargetUnion)[1]->Pop());
			eres = 1 == popTarget->PdrgpcrOutput()->Size() &&
				1 == popLeftDedup->Pdrgpcr()->Size() &&
				1 == popRightDedup->Pdrgpcr()->Size() &&
				(*popLeftDedup->Pdrgpcr())[0] ==
					(*(*popTarget->PdrgpdrgpcrInput())[0])[0] &&
				(*popRightDedup->Pdrgpcr())[0] ==
					(*(*popTarget->PdrgpdrgpcrInput())[1])[0]
				? GPOS_OK
				: GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprSource->Release();
	pdrgpcrSubset->Release();
	pexprUnion->Release();
	pexprLeft->Release();
	pexprRight->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

// The same six construction probes are proved by FormalSQLExpressionSetTest.
static GPOS_RESULT
EresExpressionSetBindings()
{
	const CHAR *names[] = {"Union", "Union*", "Intersect", "Intersect*", "Except", "Except*"};
	const COperator::EOperatorId kinds[] = {
		COperator::EopLogicalUnionAll, COperator::EopLogicalUnion,
		COperator::EopLogicalIntersectAll, COperator::EopLogicalIntersect,
		COperator::EopLogicalDifferenceAll, COperator::EopLogicalDifference};
	for (ULONG k = 0; k < GPOS_ARRAY_SIZE(kinds); ++k)
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		const std::string text = std::string(names[k]) +
			"<a0 s0 a1 a2>(Filter<p0 a3>(Input<t0>),Filter<p1 a4>(Input<t1>))|" + names[k] +
			"<a5 s1 a6 a7>(Filter<Not(Not(p0)) a8>(Input<t2>),Filter<Not(Not(p1)) a9>(Input<t3>))|"
			"t2 := t0;t3 := t1;a5 := a0;s1 := s0;a6 := a1;a7 := a2;a8 := a3;a9 := a4";
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *lc = nullptr, *rc = nullptr;
		CAutoRef<CExpression> left(fix.PexprLogicalGet("set_bind_left", 2, &lc));
		CAutoRef<CExpression> right(fix.PexprLogicalGet("set_bind_right", 2, &rc));
		CAutoRef<CExpression> lp(fix.PexprPredAtom((*lc)[0]));
		CAutoRef<CExpression> rp(fix.PexprPredAtom((*rc)[1]));
		CAutoRef<CExpression> ls(fix.PexprLogicalSelect(left.Value(), lp.Value()));
		CAutoRef<CExpression> rs(fix.PexprLogicalSelect(right.Value(), rp.Value()));
		CAutoRef<CColRefArray> reversed(GPOS_NEW(mp) CColRefArray(mp));
		reversed->Append((*rc)[1]); reversed->Append((*rc)[0]);
		CAutoRef<CExpression> source(PexprSetOpById(mp, kinds[k], ls.Value(), lc, rs.Value(), reversed.Value()));
		CDSLRewriteDecision *decision = CDSLRuleEngine::Instance()->PdecisionEvaluate(mp, rule.Value(), source.Value());
		CExpression *target = decision->PexprTarget();
		BOOL valid = EdsldecisionReady == decision->Status() && nullptr != target;
		if (valid)
		{
			auto *set = CLogicalSetOp::PopConvert(target->Pop());
			valid = kinds[k] == set->Eopid() && CColRef::Equals(set->PdrgpcrOutput(), lc) &&
				CColRef::Equals((*set->PdrgpdrgpcrInput())[0], lc) &&
				CColRef::Equals((*set->PdrgpdrgpcrInput())[1], reversed.Value());
			for (ULONG child = 0; valid && child < 2; ++child)
			{
				CExpression *predicate = (*(*target)[child])[1];
				valid = COperator::EopScalarBoolOp == predicate->Pop()->Eopid() &&
					1 == predicate->Arity() && 1 == (*predicate)[0]->Arity() &&
					(*(*predicate)[0])[0]->Matches(child == 0 ? lp.Value() : rp.Value());
			}
		}
		GPOS_DELETE(decision);
		GPOS_UNITTEST_ASSERT(valid);
	}
	return GPOS_OK;
}

// Both inputs in these construction tests are scans. Verify each alias
// against the actual column at its position in the reordered branch.
static BOOL
FReorderedScanInputs(CExpression *target, CExpression *left, CExpression *right,
					 CColRefArray *left_cols, CColRefArray *right_cols)
{
	CLogicalSetOp *set = CLogicalSetOp::PopConvert(target->Pop());
	CExpression *project = (*target)[0];
	if (project->Pop()->Eopid() != COperator::EopLogicalProject ||
		(*project)[0] != right || (*target)[1]->Pop()->Eopid() != COperator::EopLogicalGet)
		return false;
	CLogicalGet *copy = CLogicalGet::PopConvert((*target)[1]->Pop());
	CColRefArray *mapped = (*set->PdrgpdrgpcrInput())[1];
	if (copy->Ptabdesc() != CLogicalGet::PopConvert(left->Pop())->Ptabdesc() ||
		!CColRef::Equals(mapped, copy->PdrgpcrOutput()) ||
		!CColRef::Equals((*set->PdrgpdrgpcrInput())[0], left_cols) ||
		(*project)[1]->Arity() != left_cols->Size())
		return false;
	for (ULONG i = 0; i < mapped->Size(); ++i)
	{
		CExpression *item = (*(*project)[1])[i];
		if ((*mapped)[i] == (*left_cols)[i] ||
			CScalarProjectElement::PopConvert(item->Pop())->Pcr() != (*left_cols)[i] ||
			CScalarIdent::PopConvert((*item)[0]->Pop())->Pcr() != (*right_cols)[i])
			return false;
	}
	return true;
}

// These deliberately unproved templates test faithful construction, not rule
// equivalence: an explicit target input map must never be replaced by inference.
static GPOS_RESULT
EresExplicitSetOpInputMaps()
{
	const CHAR *names[] = {"Union", "Union*", "Intersect", "Intersect*", "Except", "Except*"};
	const COperator::EOperatorId kinds[] = {
		COperator::EopLogicalUnionAll, COperator::EopLogicalUnion,
		COperator::EopLogicalIntersectAll, COperator::EopLogicalIntersect,
		COperator::EopLogicalDifferenceAll, COperator::EopLogicalDifference};
	for (ULONG k = 0; k < GPOS_ARRAY_SIZE(kinds); ++k)
		for (ULONG variant = 0; variant < 5; ++variant)
		{
			CAutoMemoryPool amp;
			CMemoryPool *mp = amp.Pmp();
			CDSLTestFixture fix(mp);
			const std::string text = std::string(names[k]) +
				"<a0 s0 a1 a2>(Input<t0>,Input<t1>)|" + names[k] +
				"<a3 s1 a4 a5>(Input<t2>,Input<t3>)|s1 := s0;" +
				(variant == 4 ? "a3 := a2;" : "a3 := a0;") +
				(variant == 3
				 ? "t2 := t1;t3 := t0;a4 := a2;a5 := a1"
				 : "t2 := t0;t3 := t1;a4 := a1;OutputAttrs(a5,t1)");
			CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
			GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
			CColRefArray *left_cols = nullptr, *right_cols = nullptr;
			CAutoRef<CExpression> left(fix.PexprLogicalGet("set_left", 2, &left_cols));
			CAutoRef<CExpression> right(fix.PexprLogicalGet("set_right", variant == 2 ? 3 : 2, &right_cols));
			for (ULONG col = 0; col < right_cols->Size(); ++col)
				(*right_cols)[col]->MarkAsUsed();
			CAutoRef<CColRefArray> source_right(GPOS_NEW(mp) CColRefArray(mp));
			source_right->Append((*right_cols)[variant == 1 ? 1 : 0]);
			source_right->Append((*right_cols)[variant == 1 ? 0 : 1]);
			CAutoRef<CExpression> source(PexprSetOpById(mp, kinds[k], left.Value(),
				left_cols, right.Value(), source_right.Value()));
			CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
			CDSLMatcher matcher(mp, rule.Value());
			CDSLConstraintChecker checker(mp);
			GPOS_UNITTEST_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source.Value(), model.Value()));
			GPOS_UNITTEST_ASSERT(checker.FCheck(rule.Value(), model.Value()));
			CDSLInstantiator instantiator(mp);
			CAutoRef<CExpression> target(instantiator.PexprInstantiate(rule.Value(), model.Value()));
			if (variant == 2 || variant == 4)
			{
				GPOS_UNITTEST_ASSERT(nullptr == target.Value());
				continue;
			}
			GPOS_UNITTEST_ASSERT(nullptr != target.Value());
			auto *op = CLogicalSetOp::PopConvert(target->Pop());
			GPOS_UNITTEST_ASSERT(op->Eopid() == kinds[k]);
			GPOS_UNITTEST_ASSERT(CColRef::Equals(op->PdrgpcrOutput(), left_cols));
			if (variant == 3)
				GPOS_UNITTEST_ASSERT(FReorderedScanInputs(target.Value(), left.Value(), right.Value(), left_cols, right_cols));
			else
			{
				GPOS_UNITTEST_ASSERT(CColRef::Equals((*op->PdrgpdrgpcrInput())[0], left_cols));
				GPOS_UNITTEST_ASSERT(CColRef::Equals((*op->PdrgpdrgpcrInput())[1], right_cols));
			}
		}
	return GPOS_OK;
}

// Construction coverage, not equivalence certificates for arbitrary templates.
static GPOS_RESULT
EresTypedOutputColumnProjection()
{
	const CHAR *names[] = {"Union", "Union*", "Intersect", "Intersect*", "Except", "Except*"};
	const COperator::EOperatorId kinds[] = {
		COperator::EopLogicalUnionAll, COperator::EopLogicalUnion,
		COperator::EopLogicalIntersectAll, COperator::EopLogicalIntersect,
		COperator::EopLogicalDifferenceAll, COperator::EopLogicalDifference};
	for (ULONG k = 0; k < GPOS_ARRAY_SIZE(kinds); ++k)
	for (BOOL distinct : {false, true})
	for (ULONG width : {1UL, 3UL})
	for (ULONG variant = 0; variant < 4; ++variant)
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		const std::string set = std::string(names[k]) + "<a4 s2 a5 a6>(Input<t2>,Input<t3>)";
		const std::string text = std::string(names[k]) + "<a0 s0 a1 a2>(Input<t0>,Input<t1>)|" +
			(distinct ? "Proj*" : "Proj") + (3 == variant ? "<a3 s1 Item()>(" : "<a3 s1>(") +
			(2 == variant ? "Input<t3>)|t3 := t1;s1 := s0;" : set + ")|t2 := t0;t3 := t1;s1 := s0;") +
			(1 == variant ? "a3 := a2" : "a3 := a0") +
			(2 == variant ? "" : ";a4 := a0;s2 := s0;a5 := a1;a6 := a2");
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *lc = nullptr, *rc = nullptr;
		CAutoRef<CExpression> left(fix.PexprLogicalGet("project_set_left", width, &lc));
		CAutoRef<CExpression> right(fix.PexprLogicalGet("project_set_right", width, &rc));
		CAutoRef<CExpression> source(PexprSetOpById(mp, kinds[k], left.Value(), lc, right.Value(), rc));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(), source.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
		CDSLInstantiator inst(mp);
		CAutoRef<CExpression> target(inst.PexprInstantiate(rule.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT((0 == variant) == (nullptr != target.Value()));
		if (nullptr != target.Value())
		{
			GPOS_UNITTEST_ASSERT((distinct ? COperator::EopLogicalGbAgg : COperator::EopLogicalProject) == target->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT(kinds[k] == (*target)[0]->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT(FOutputContains(target.Value(), lc));
			if (distinct)
			{
				GPOS_UNITTEST_ASSERT(CColRef::Equals(CLogicalGbAgg::PopConvert(target->Pop())->Pdrgpcr(), lc));
				CExpressionHandle handle(mp);
				handle.Attach(target.Value());
				CAutoRef<CXformSimplifyGbAgg> simplify(GPOS_NEW(mp) CXformSimplifyGbAgg(mp));
				GPOS_UNITTEST_ASSERT(CXform::ExfpHigh == simplify->Exfp(handle));
			}
			else
				GPOS_UNITTEST_ASSERT(0 == (*target)[1]->Arity());
		}
	}
	return GPOS_OK;
}

// A moved grouping exposes only its keys, even when the underlying Input
// still has the complete SetOp row. Test both implicit and explicit maps.
// Constructor probe. A shared, permuted arm cannot supply an unrelated
// input. A nested independent arm must still follow both positional maps.
static GPOS_RESULT
EresNestedSetMaps()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *lc = nullptr, *rc = nullptr, *tc = nullptr;
	CAutoRef<CExpression> left(fix.PexprLogicalGet("set_left", 2, &lc));
	CAutoRef<CExpression> right(fix.PexprLogicalGet("set_right", 2, &rc));
	CAutoRef<CExpression> third(fix.PexprLogicalGet("set_third", 2, &tc));
	for (BOOL cycle : {false, true})
	{
		auto *last = cycle ? rc : tc;
		CAutoRef<CColRefArray> reversed(GPOS_NEW(mp) CColRefArray(mp));
		reversed->Append((*last)[1]);
		reversed->Append((*last)[0]);
		CAutoRef<CExpression> tail(PexprSetOp(mp, false, right.Value(), rc,
			cycle ? right.Value() : third.Value(), reversed.Value()));
		CAutoRef<CExpression> source(PexprSetOp(mp, false, left.Value(), lc, tail.Value(), rc));
		const std::string text = std::string(
			"Union<a0 s0 a1 a2>(Input<t0>,Union<a2 s1 a3 a4>(Input<t1>,Input<t2>))|"
			"Union<a5 s2 a6 a7>(Input<t3>,Input<t4>)|"
			"t3 := t0;t4 := t2;a5 := a0;s2 := s0;a7 := a0;") + (cycle ? "a6 := a2" : "a6 := a1");
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(rule.Value() && CDSLMatcher(mp, rule.Value()).FMatch(
			rule->PfragSrc()->PopRoot(), source.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
		CAutoRef<CExpression> target(CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(cycle == (target.Value() == nullptr));
		if (!cycle)
		{
			auto *inputs = CLogicalSetOp::PopConvert(target->Pop())->PdrgpdrgpcrInput();
			GPOS_UNITTEST_ASSERT(CColRef::Equals((*inputs)[1], reversed.Value()));
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresTypedGroupingSetMaps()
{
	for (BOOL distinct : {false, true})
	for (BOOL explicit_maps : {false, true})
	for (BOOL full_output : {false, true})
	for (BOOL shared_input : {false, true})
	for (BOOL permuted : {false, true})
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		const std::string text = std::string("Proj*<a0 s0>(") +
			(distinct ? "Union*" : "Union") + "<a1 s1 a10 a11>(Input<t0>,Input<t1>))|" +
			(explicit_maps ? "Union*<a2 s2 a12 a13>" : "Union*<a2 s2>") +
			"(Proj*<a3 s3>(Input<t2>),Proj*<a4 s4>(Input<t3>))|"
			"t2 := t0;t3 := t1;a3 := a0;s3 := s0;a4 := a0;s4 := s0;" +
			(full_output ? "a2 := a1;s2 := s1" : "a2 := a0;s2 := s0") +
			(explicit_maps ? ";a12 := a2;a13 := a2" : "");
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CColRefArray *lc = nullptr, *rc = nullptr;
		CAutoRef<CExpression> left(fix.PexprLogicalGet("group_set_left", 2, &lc));
		CExpression *r = nullptr;
		if (shared_input)
		{
			r = left.Value();
			r->AddRef();
			rc = lc;
		}
		else r = fix.PexprLogicalGet("group_set_right", 2, &rc);
		CAutoRef<CExpression> right(r);
		CAutoRef<CColRefArray> right_map(GPOS_NEW(mp) CColRefArray(mp));
		right_map->Append((*rc)[permuted ? 1 : 0]);
		right_map->Append((*rc)[permuted ? 0 : 1]);
		CAutoRef<CExpression> set(PexprSetOp(mp, distinct, left.Value(), lc,
			right.Value(), right_map.Value()));
		CAutoRef<CColRefArray> keys(GPOS_NEW(mp) CColRefArray(mp));
		keys->Append((*CLogicalSetOp::PopConvert(set->Pop())->PdrgpcrOutput())[0]);
		CAutoRef<CExpression> source(fix.PexprLogicalGbAgg(set.Value(), keys.Value()));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(
			rule->PfragSrc()->PopRoot(), source.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
		CDSLInstantiator inst(mp);
		CAutoRef<CExpression> target(inst.PexprInstantiate(rule.Value(), model.Value()));
		// Later SetOp inputs cannot own the common output identities. A
		// deliberately shared, unrenamed source is a rejection case, not a
		// license to alias two range variables while rebuilding the set.
		const BOOL rejected = full_output || shared_input;
		if (rejected != (nullptr == target.Value()))
		{
			CWStringDynamic diagnostic(mp);
			diagnostic.AppendFormat(GPOS_WSZ_LIT("grouping map: distinct=%d explicit=%d full=%d shared=%d permuted=%d"),
				distinct, explicit_maps, full_output, shared_input, permuted);
			GPOS_TRACE(diagnostic.GetBuffer());
		}
		GPOS_UNITTEST_ASSERT(rejected == (nullptr == target.Value()));
		if (nullptr != target.Value())
		{
			CExpression *result = target.Value();
			while (COperator::EopLogicalSelect == result->Pop()->Eopid() ||
				   COperator::EopLogicalProject == result->Pop()->Eopid())
				result = (*result)[0];
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalUnion == result->Pop()->Eopid());
			CLogicalSetOp *op = CLogicalSetOp::PopConvert(result->Pop());
			GPOS_UNITTEST_ASSERT(CColRef::Equals(op->PdrgpcrOutput(), keys.Value()));
			for (ULONG i = 0; i < 2; ++i)
				GPOS_UNITTEST_ASSERT(FOutputContains((*result)[i], (*op->PdrgpdrgpcrInput())[i]));
			CExpression *rhs = (*result)[1];
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == rhs->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalGet == (*rhs)[0]->Pop()->Eopid());
			CColRefArray *rhs_columns = CLogicalGet::PopConvert((*rhs)[0]->Pop())->PdrgpcrOutput();
			GPOS_UNITTEST_ASSERT((*CLogicalGbAgg::PopConvert(rhs->Pop())->Pdrgpcr())[0] ==
				(*rhs_columns)[permuted ? 1 : 0]);
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresCTEExportColumnUsage()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *columns = nullptr;
	CAutoRef<CExpression> table(fix.PexprLogicalGet("cte_usage", 3, &columns));
	// Reuse table column identities without requiring synthetic table stats.
	columns->AddRef();
	CAutoRef<CExpression> input(GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, columns,
			GPOS_NEW(mp) IDatum2dArray(mp))));
	// Query-level pruning happened before a rewrite exported these columns.
	for (ULONG i = 0; i < columns->Size(); ++i)
	{
		(*columns)[i]->MarkAsUnknown();
		(*columns)[i]->MarkAsUnused();
	}
	CCTEInfo *ctes = COptCtxt::PoctxtFromTLS()->Pcteinfo();
	for (ULONG width = 0; width <= columns->Size(); ++width)
	{
		CAutoRef<CColRefArray> exported(GPOS_NEW(mp) CColRefArray(mp));
		for (ULONG i = 0; i < width; ++i)
			exported->Append((*columns)[i]);
		CExpression *producer = CXformUtils::PexprAddCTEProducer(
			mp, ctes->next_id(), exported.Value(), input.Value());
		CColRefArray *outputs =
			CLogicalCTEProducer::PopConvert(producer->Pop())->Pdrgpcr();
		GPOS_UNITTEST_ASSERT(width == outputs->Size());
		for (ULONG i = 0; i < width; ++i)
		{
			GPOS_UNITTEST_ASSERT((*outputs)[i] != (*columns)[i]);
			GPOS_UNITTEST_ASSERT(CColRef::EUsed == (*outputs)[i]->GetUsage());
		}
		for (ULONG i = 0; i < columns->Size(); ++i)
			GPOS_UNITTEST_ASSERT(CColRef::EUnused == (*columns)[i]->GetUsage());
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresNativeGroupingSetBindingColumns()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL distinct : {false, true})
	for (BOOL missing : {false, true})
	{
		CColRefArray *leftCols = nullptr, *rightCols = nullptr;
		CExpression *left = fix.PexprLogicalGet("group_set_left", 2, &leftCols);
		CExpression *right = fix.PexprLogicalGet("group_set_right", 2, &rightCols);
		CColRefArray *leftMap = GPOS_NEW(mp) CColRefArray(mp);
		CColRefArray *rightMap = GPOS_NEW(mp) CColRefArray(mp);
		leftMap->Append((*leftCols)[0]); rightMap->Append((*rightCols)[0]);
		CExpression *set = PexprSetOp(mp, distinct, left, leftMap, right, rightMap);
		CColRefArray *keys = GPOS_NEW(mp) CColRefArray(mp);
		keys->Append((*leftCols)[missing ? 1 : 0]);
		// A Memo binding can select a pruned SetOp below the original grouping.
		CExpression *source = fix.PexprLogicalGbAgg(set, keys);
		CXform *xform = distinct
			? static_cast<CXform *>(GPOS_NEW(mp) CXformPushGbBelowUnion(mp))
			: static_cast<CXform *>(GPOS_NEW(mp) CXformPushGbBelowUnionAll(mp));
		CXformContext *context = GPOS_NEW(mp) CXformContext(mp);
		CXformResult *result = GPOS_NEW(mp) CXformResult(mp);
		xform->Transform(context, result, source);
		GPOS_UNITTEST_ASSERT(result->Size() == (missing ? 0UL : 1UL));
		if (!missing)
		{
			CExpression *target = (*result->Pdrgpexpr())[0];
			CExpression *targetSet = (*target)[0];
			GPOS_UNITTEST_ASSERT(CColRef::Equals(CLogicalGbAgg::PopConvert(target->Pop())->Pdrgpcr(), keys));
			for (ULONG branch = 0; branch < 2; ++branch)
				GPOS_UNITTEST_ASSERT((*targetSet)[branch]->DeriveOuterReferences()->Size() == 0);
		}
		result->Release(); context->Release(); xform->Release();
		source->Release(); keys->Release(); set->Release();
		leftMap->Release(); rightMap->Release(); left->Release(); right->Release();
	}
	return GPOS_OK;
}

// Both right-hand alternatives are empty. The guard can establish demand
// safety for the Select, while IntersectAll needs a different proof.
static GPOS_RESULT
EresEmptyUnionMemoBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, unionDedupRule));
	GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
	CDSLRulePrefixIndex index(mp);
	index.Insert(rule.Value(), 0, COperator::EopLogicalUnion);
	CAutoRef<CXformUnion2UnionAll> native(GPOS_NEW(mp) CXformUnion2UnionAll(mp));
	CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
	CAutoRef<CColRefArray> zero(GPOS_NEW(mp) CColRefArray(mp));
	CAutoRef<CExpression> empty(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp)
		CLogicalConstTableGet(mp, GPOS_NEW(mp) CColRefArray(mp), GPOS_NEW(mp) IDatum2dArray(mp))));
	CAutoRef<CExpression> yes(CUtils::PexprScalarConstBool(mp, true));
	CAutoRef<CExpression> safe(fix.PexprLogicalSelect(empty.Value(), yes.Value()));
	CAutoRef<CExpression> opaque(PexprSetOpById(mp, COperator::EopLogicalIntersectAll,
		empty.Value(), zero.Value(), empty.Value(), zero.Value()));
	auto check = [&](CEngine &engine, CExpression *right, BOOL nativeReady, BOOL dslReady) -> GPOS_RESULT {
		CAutoRef<CExpression> source(PexprSetOp(mp, true, empty.Value(), zero.Value(), right, zero.Value()));
		CGroupExpression *root = CEngine::PgexprFirst(engine.PgroupInsert(
			nullptr, source.Value(), CXform::ExfInvalid, nullptr, false));
		CBinding binder;
		CAutoRef<CExpression> leaf(binder.PexprExtract(mp, root, native->PexprPattern(), nullptr));
		CAutoRef<CXformResult> results(GPOS_NEW(mp) CXformResult(mp));
		native->Transform(context.Value(), results.Value(), leaf.Value());
		GPOS_UNITTEST_ASSERT(results->Pdrgpexpr()->Size() == (nativeReady ? 1UL : 0UL));

		CAutoRef<CExpressionArray> bindings(index.PdrgpexprBindings(mp, root));
		BOOL sawReady = false, sawRejected = false;
		for (ULONG i = 0; i < bindings->Size(); ++i)
		{
			CExpression *binding = (*bindings.Value())[i];
			CDSLRewriteDecision *decision = CDSLRuleEngine::Instance()->PdecisionEvaluate(mp, rule.Value(), binding);
			CExpression *target = decision->PexprTarget();
			GPOS_UNITTEST_ASSERT((nullptr != target) == dslproperties::FQueryDemandInsensitive((*binding)[1]));
			if (target)
			{
				GPOS_UNITTEST_ASSERT(COperator::EopLogicalLimit == target->Pop()->Eopid() &&
					(*(*target)[0])[1]->Pgexpr() == (*binding)[1]->Pgexpr());
				sawReady = true;
			}
			else
				sawRejected = true;
			GPOS_DELETE(decision);
		}
		GPOS_UNITTEST_ASSERT(sawReady == dslReady && sawRejected);
		return GPOS_OK;
	};
	for (BOOL safeFirst : {false, true})
	{
		CEngine engine(mp);
		CExpression *first = safeFirst ? safe.Value() : opaque.Value();
		CExpression *second = safeFirst ? opaque.Value() : safe.Value();
		CGroup *group = engine.PgroupInsert(nullptr, first, CXform::ExfInvalid, nullptr, false);
		GPOS_UNITTEST_ASSERT(group == engine.PgroupInsert(group, second, CXform::ExfInvalid, nullptr, false));
		GPOS_UNITTEST_ASSERT(GPOS_OK == check(engine, first, safeFirst, true));
	}
	// A bounded Input can end before the operator that establishes or prevents safety.
	for (BOOL provable : {false, true})
	{
		CEngine engine(mp);
		CExpression *right = provable ? empty.Value() : opaque.Value();
		right->AddRef();
		for (ULONG i = 0; i < 132; ++i)
		{
			CExpression *next = fix.PexprLogicalSelect(right, yes.Value());
			right->Release();
			right = next;
		}
		CAutoRef<CExpression> arm(right);
		GPOS_UNITTEST_ASSERT(GPOS_OK == check(engine, right, provable, provable));
	}
	// At a deeper group the index prefers the native alternative, although
	// native leaf expansion starts with the earlier DSL-produced Select.
	CEngine engine(mp);
	CGroupExpression *origin = CEngine::PgexprFirst(engine.PgroupInsert(nullptr,
		empty.Value(), CXform::ExfInvalid, nullptr, false));
	CGroup *group = engine.PgroupInsert(nullptr, safe.Value(), CXform::ExfDSLRuleSelect, origin, false);
	GPOS_UNITTEST_ASSERT(group == engine.PgroupInsert(group, opaque.Value(), CXform::ExfInvalid, nullptr, false));
	CAutoRef<CExpression> nested(PexprSetOp(mp, false, empty.Value(), zero.Value(), safe.Value(), zero.Value()));
	GPOS_UNITTEST_ASSERT(GPOS_OK == check(engine, nested.Value(), true, true));
	return GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresNativeGroupingSetBindingColumns),
		GPOS_UNITTEST_FUNC(EresEmptyUnionMemoBindings),
		GPOS_UNITTEST_FUNC(EresTypedGroupingSetMaps),
		GPOS_UNITTEST_FUNC(EresNestedSetMaps),
		GPOS_UNITTEST_FUNC(EresExplicitSetOpInputMaps),
		GPOS_UNITTEST_FUNC(EresTypedOutputColumnProjection),
		GPOS_UNITTEST_FUNC(EresExpressionSetBindings),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_PhysicalImplementation),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_PhysicalSetOpDXL),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_MatchAndDistinctGate),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_SetOpKindsMatchAndInstantiate),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_SetInputProjectionBindings),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_SetInputBindingsBuildJoin),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_NarySetOpUsesAssociativeView),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_InstantiatePreservesColumnMaps),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_OutputBindingBuildsFullRowDedup),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_DistinctUnionViewMatchesFullRowDedup),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_GroupingSubsetPushesBelowDistinctUnion),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_GroupingSubsetPushesBelowUnionAll),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_SwapsBranchesByConstraints),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_RejectsRemapAcrossOptimizerGbAgg),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_CorpusTwoProjects),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_CorpusNestedDistinctProjects),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_JoinDistributionBuildsFreshBranches),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_LeftJoinDistributionBuildsFreshBranches),
		GPOS_UNITTEST_FUNC(
			CDSLUnionTest::EresUnittest_JoinDistributionRejectsDistinctUnion),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_SharedBranchesUseCTE),
		GPOS_UNITTEST_FUNC(EresCTEExportColumnUsage),
		GPOS_UNITTEST_FUNC(CDSLUnionTest::EresUnittest_StatsIgnoreOuterColumns),
	};
	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_PhysicalImplementation()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
	for (auto kind :
		 {COperator::EopLogicalUnion, COperator::EopLogicalIntersect,
		  COperator::EopLogicalIntersectAll, COperator::EopLogicalDifference,
		  COperator::EopLogicalDifferenceAll})
	{
		CAutoRef<CXformImplementUnion> xform(
			kind == COperator::EopLogicalUnion
				? GPOS_NEW(mp) CXformImplementUnion(mp)
				: GPOS_NEW(mp) CXformImplementSetOp(mp));
		for (ULONG count : {0u, 2u})
		{
			auto *left_cols = GPOS_NEW(mp) CColRefArray(mp);
			auto *right_cols = GPOS_NEW(mp) CColRefArray(mp);
			for (ULONG i = 0; i < count; ++i)
			{
				left_cols->Append(fix.PcrCreateInt4("left"));
				right_cols->Append(fix.PcrCreateInt4("right"));
			}
			CAutoRef<CExpression> left(GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CLogicalConstTableGet(
						mp, left_cols, GPOS_NEW(mp) IDatum2dArray(mp))));
			CAutoRef<CExpression> right(GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CLogicalConstTableGet(
						mp, right_cols, GPOS_NEW(mp) IDatum2dArray(mp))));
			CAutoRef<CExpression> expr(PexprSetOpById(
				mp, kind, left.Value(), left_cols, right.Value(), right_cols));
			CAutoRef<CXformResult> result(GPOS_NEW(mp) CXformResult(mp));
			xform->Transform(context.Value(), result.Value(), expr.Value());
			GPOS_UNITTEST_ASSERT(result->Size() == (count == 0 ? 1 : 2));
			for (ULONG i = 0; i < result->Size(); ++i)
			{
				auto *alt = (*result->Pdrgpexpr())[i];
				auto *op = static_cast<CPhysicalUnion *>(alt->Pop());
				GPOS_UNITTEST_ASSERT(
					alt->Arity() == 2 && (*alt)[0] == left.Value() &&
					(*alt)[1] == right.Value() && !op->FPassThruStats());
				CExpressionHandle handle(mp);
				CAutoRef<CColRefSet> required(GPOS_NEW(mp) CColRefSet(mp));
				CAutoRef<CColRefSet> child(op->PcrsRequired(
					mp, handle, required.Value(), 1, nullptr, 0));
				GPOS_UNITTEST_ASSERT(child->Size() == count);
				if (kind != COperator::EopLogicalUnion)
				{
					auto *setop = static_cast<CPhysicalSetOp *>(op);
					GPOS_UNITTEST_ASSERT(setop->Kind() == kind &&
										 setop->FInputOrderSensitive());
					CAutoRef<COrderSpec> required_order(
						setop->PosRequired(mp, handle, nullptr, 1, nullptr, 0));
					CAutoRef<COrderSpec> delivered_order(
						setop->PosDerive(mp, handle));
					GPOS_UNITTEST_ASSERT(required_order->UlSortColumns() ==
										 (op->FHash() ? 0 : count));
					GPOS_UNITTEST_ASSERT(delivered_order->UlSortColumns() ==
										 (op->FHash() ? 0 : count));
				}
			}
			if (count > 0)
			{
				GPOS_UNITTEST_ASSERT(!(*result->Pdrgpexpr())[0]->Pop()->Matches(
					(*result->Pdrgpexpr())[1]->Pop()));
				auto *original = static_cast<CPhysicalUnion *>(
					(*result->Pdrgpexpr())[0]->Pop());
				auto *remapped = GPOS_NEW(mp) CColRef2dArray(mp);
				remapped->Append(PdrgpcrCopy(mp, left_cols));
				auto *reversed = GPOS_NEW(mp) CColRefArray(mp);
				reversed->Append((*right_cols)[1]);
				reversed->Append((*right_cols)[0]);
				remapped->Append(reversed);
				original->PdrgpcrOutput()->AddRef();
				CAutoRef<CPhysicalUnion> different(
					kind == COperator::EopLogicalUnion
						? GPOS_NEW(mp) CPhysicalUnion(
							  mp, original->PdrgpcrOutput(), remapped, false)
						: GPOS_NEW(mp)
							  CPhysicalSetOp(mp, original->PdrgpcrOutput(),
											 remapped, false, kind));
				GPOS_UNITTEST_ASSERT(!original->Matches(different.Value()));
			}
		}
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_PhysicalSetOpDXL()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	const CHAR *xml =
		"<dxl:DXLMessage xmlns:dxl=\"http://greenplum.com/dxl/2010/12/\">"
		"<dxl:Plan Id=\"0\" SpaceSize=\"0\">"
		"<dxl:PhysicalSetOp SetOpType=\"5\" SetOpHash=\"false\">"
		"<dxl:Properties><dxl:Cost StartupCost=\"0\" TotalCost=\"1\" "
		"Rows=\"1\" Width=\"0\"/></dxl:Properties>"
		"<dxl:ProjList/><dxl:Filter/>"
		"<dxl:Result><dxl:Properties><dxl:Cost StartupCost=\"0\" "
		"TotalCost=\"1\" Rows=\"1\" Width=\"0\"/></dxl:Properties>"
		"<dxl:ProjList/><dxl:Filter/><dxl:OneTimeFilter/></dxl:Result>"
		"<dxl:Result><dxl:Properties><dxl:Cost StartupCost=\"0\" "
		"TotalCost=\"1\" Rows=\"1\" Width=\"0\"/></dxl:Properties>"
		"<dxl:ProjList/><dxl:Filter/><dxl:OneTimeFilter/></dxl:Result>"
		"</dxl:PhysicalSetOp></dxl:Plan></dxl:DXLMessage>";
	ULLONG id, size;
	CAutoRef<gpdxl::CDXLNode> parsed(
		gpdxl::CDXLUtils::GetPlanDXLNode(mp, xml, nullptr, &id, &size));
	for (auto kind :
		 {gpdxl::EdxlsetopIntersect, gpdxl::EdxlsetopIntersectAll,
		  gpdxl::EdxlsetopDifference, gpdxl::EdxlsetopDifferenceAll})
		for (BOOL hash : {false, true})
		{
			CAutoRef<gpdxl::CDXLNode> node(GPOS_NEW(mp) gpdxl::CDXLNode(
				mp, GPOS_NEW(mp) gpdxl::CDXLPhysicalSetOp(mp, kind, hash)));
			parsed->GetProperties()->AddRef();
			node->SetProperties(parsed->GetProperties());
			for (ULONG i = 0; i < parsed->Arity(); ++i)
			{
				(*parsed)[i]->AddRef();
				node->AddChild((*parsed)[i]);
			}
			// The shared physical-child parser must also retain n-ary inputs.
			(*parsed)[2]->AddRef();
			node->AddChild((*parsed)[2]);
			CWStringDynamic text(mp);
			COstreamString stream(&text);
			gpdxl::CDXLUtils::SerializePlan(mp, stream, node.Value(), 0, 0,
											true, false);
			CHAR *serialized =
				gpdxl::CDXLUtils::CreateMultiByteCharStringFromWCString(
					mp, text.GetBuffer());
			CAutoRef<gpdxl::CDXLNode> roundtrip(
				gpdxl::CDXLUtils::GetPlanDXLNode(mp, serialized, nullptr, &id,
												 &size));
			GPOS_DELETE_ARRAY(serialized);
			GPOS_UNITTEST_ASSERT(roundtrip->GetOperator()->GetDXLOperator() ==
								 gpdxl::EdxlopPhysicalSetOp);
			auto *op = static_cast<gpdxl::CDXLPhysicalSetOp *>(
				roundtrip->GetOperator());
			GPOS_UNITTEST_ASSERT(op->Kind() == kind && op->FHash() == hash &&
								 roundtrip->Arity() == 5);
		}
	return GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_StatsIgnoreOuterColumns()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *left_cols = GPOS_NEW(mp) CColRefArray(mp);
	CColRefArray *right_cols = GPOS_NEW(mp) CColRefArray(mp);
	left_cols->Append(fix.PcrCreateInt4("left"));
	right_cols->Append(fix.PcrCreateInt4("right"));
	CExpression *left = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, left_cols,
			GPOS_NEW(mp) IDatum2dArray(mp)));
	CExpression *right = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, right_cols,
			GPOS_NEW(mp) IDatum2dArray(mp)));
	CExpression *expr = PexprSetOp(mp, false, left, left_cols, right, right_cols);
	CColRef *outer = fix.PcrCreateInt4("outer");
	CColRefSet *requested = GPOS_NEW(mp) CColRefSet(mp, left_cols);
	requested->Include(outer);
	CReqdPropRelational *required = GPOS_NEW(mp) CReqdPropRelational(requested);
	IStatistics *stats = expr->PstatsDerive(required, nullptr);
	CReqdPropRelational *derived = stats->GetReqdRelationalProps(mp);
	BOOL valid = derived->PcrsStat()->FMember((*left_cols)[0]) &&
		!derived->PcrsStat()->FMember(outer) && requested->FMember(outer);
	derived->Release();
	required->Release();
	expr->Release();
	left->Release();
	right->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_SetOpKindsMatchAndInstantiate()
{
	struct SCase
	{
		const CHAR *rule;
		COperator::EOperatorId eopid;
	};
	const SCase cases[] = {
		{"Union<a0 s0>(Input<t0>,Input<t1>)|Union<a1 s1>"
		 "(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		 "AttrsEq(a1,a0);SchemaEq(s1,s0)",
		 COperator::EopLogicalUnionAll},
		{"Union*<a0 s0>(Input<t0>,Input<t1>)|Union*<a1 s1>"
		 "(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		 "AttrsEq(a1,a0);SchemaEq(s1,s0)",
		 COperator::EopLogicalUnion},
		{"Intersect*<a0 s0>(Input<t0>,Input<t1>)|Intersect*<a1 s1>"
		 "(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		 "AttrsEq(a1,a0);SchemaEq(s1,s0)",
		 COperator::EopLogicalIntersect},
		{"Intersect<a0 s0>(Input<t0>,Input<t1>)|Intersect<a1 s1>"
		 "(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		 "AttrsEq(a1,a0);SchemaEq(s1,s0)",
		 COperator::EopLogicalIntersectAll},
		{"Except*<a0 s0>(Input<t0>,Input<t1>)|Except*<a1 s1>"
		 "(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		 "AttrsEq(a1,a0);SchemaEq(s1,s0)",
		 COperator::EopLogicalDifference},
		{"Except<a0 s0>(Input<t0>,Input<t1>)|Except<a1 s1>"
		 "(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		 "AttrsEq(a1,a0);SchemaEq(s1,s0)",
		 COperator::EopLogicalDifferenceAll}};

	for (ULONG ul = 0; ul < GPOS_ARRAY_SIZE(cases); ul++)
	for (BOOL bindings : {false, true})
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		std::string text = cases[ul].rule;
		if (bindings)
		{
			text.replace(text.rfind('|') + 1, std::string::npos,
				"t2 := t0;t3 := t1;a1 := a0;s1 := s0");
			// A typed target must still declare its ordered output contract.
			std::string unspecified = text;
			unspecified.erase(unspecified.find("<a1 s1>"), 7);
			CAutoRef<CDSLRule> rejected(PdslruleParseLocal(mp, unspecified.c_str()));
			GPOS_UNITTEST_ASSERT(nullptr == rejected.Value());
		}
		CDSLRule *prule = PdslruleParseLocal(mp, text.c_str(),
			bindings ? EDslSyntax::V2 : EDslSyntax::Compat);
		CColRefArray *pdrgpcrLeft = nullptr, *pdrgpcrRight = nullptr;
		CExpression *pexprLeft =
			fix.PexprLogicalGet("set_left", 2, &pdrgpcrLeft);
		CExpression *pexprRight =
			fix.PexprLogicalGet("set_right", 2, &pdrgpcrRight);
		CAutoRef<CColRefArray> right_map(GPOS_NEW(mp) CColRefArray(mp));
		right_map->Append((*pdrgpcrRight)[1]);
		right_map->Append((*pdrgpcrRight)[0]);
		CExpression *pexprSource = PexprSetOpById(
			mp, cases[ul].eopid, pexprLeft, pdrgpcrLeft, pexprRight,
			right_map.Value());
		// These distributed fixture scans have no structural ROW_NUMBER bound.
		const BOOL ranks = cases[ul].eopid == COperator::EopLogicalIntersectAll ||
			cases[ul].eopid == COperator::EopLogicalDifferenceAll;
		GPOS_UNITTEST_ASSERT(dslproperties::FRelationalTreeProvablyErrorFree(pexprSource) == !ranks);
		GPOS_UNITTEST_ASSERT(dslproperties::FQueryDemandInsensitive(pexprSource) ==
			(cases[ul].eopid == COperator::EopLogicalUnionAll));
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		CDSLConstraintChecker checker(mp);
		CExpression *pexprTarget = nullptr;
		if (nullptr != prule &&
			matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel) &&
			checker.FCheck(prule, pmodel))
		{
			CDSLInstantiator instantiator(mp);
			pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		}
		BOOL ok = nullptr != pexprTarget &&
			pexprTarget->Pop()->Eopid() == cases[ul].eopid;
		if (ok)
		{
			auto *op = CLogicalSetOp::PopConvert(pexprTarget->Pop());
			ok = CColRef::Equals(op->PdrgpcrOutput(), pdrgpcrLeft) &&
				CColRef::Equals((*op->PdrgpdrgpcrInput())[0], pdrgpcrLeft) &&
				CColRef::Equals((*op->PdrgpdrgpcrInput())[1], right_map.Value());
		}
		CRefCount::SafeRelease(pexprTarget);
		pmodel->Release();
		pexprSource->Release();
		pexprLeft->Release();
		pexprRight->Release();
		CRefCount::SafeRelease(prule);
		if (!ok)
			return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_SetInputProjectionBindings()
{
	const CHAR *names[] = {"Union", "Union*", "Intersect", "Intersect*", "Except", "Except*"};
	const COperator::EOperatorId kinds[] = {COperator::EopLogicalUnionAll,
		COperator::EopLogicalUnion, COperator::EopLogicalIntersectAll,
		COperator::EopLogicalIntersect, COperator::EopLogicalDifferenceAll,
		COperator::EopLogicalDifference};
	for (ULONG kind = 0; kind < GPOS_ARRAY_SIZE(names); ++kind)
	for (ULONG branch = 0; branch < 2; ++branch)
	for (ULONG invalid = 0; invalid < 3; ++invalid)
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		std::string rule = std::string(names[kind]) +
			"<a0 s0 a1 a2>(Input<t0>,Input<t1>)|Proj*<a3 s1>(Input<t2>)|"
			"s1 := s0;t2 := t" + std::to_string(branch) + ";";
		// An available same-width vector is still not a captured positional
		// program: only a1/a2 paired with s0 establish that correspondence.
		rule += invalid == 2 ? "OutputAttrs(a3,t" + std::to_string(branch) + ")"
			: "a3 := a" + std::to_string(invalid ? 0 : branch + 1);
		CDSLRule *parsed = PdslruleParseLocal(mp, rule.c_str());
		CColRefArray *left_cols = nullptr, *right_cols = nullptr, *output = nullptr;
		CExpression *left = fix.PexprLogicalGet("map_left", 2, &left_cols);
		CExpression *right = fix.PexprLogicalGet("map_right", 2, &right_cols);
		CExpression *identities = fix.PexprLogicalGet("map_output", 2, &output);
		CExpression *source = PexprSetOpById(mp, kinds[kind], left, left_cols,
			right, right_cols, output);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, parsed);
		CDSLConstraintChecker checker(mp);
		BOOL ok = nullptr != parsed && matcher.FMatch(parsed->PfragSrc()->PopRoot(), source, model)
			&& checker.FCheck(parsed, model);
		CExpression *target = nullptr;
		if (ok)
		{
			CDSLInstantiator instantiator(mp);
			target = instantiator.PexprInstantiate(parsed, model);
		}
		if (invalid)
			ok &= nullptr == target;
		else
		{
			ok &= nullptr != target && target->Pop()->Eopid() == COperator::EopLogicalGbAgg
				&& (*target)[0]->Pop()->Eopid() == COperator::EopLogicalProject;
			if (ok)
			{
				CExpression *items = (*(*target)[0])[1];
				CColRefArray *inputs = branch ? right_cols : left_cols;
				ok &= FOutputContains(target, output) && items->Arity() == output->Size();
				for (ULONG i = 0; ok && i < items->Arity(); ++i)
					ok &= CScalarProjectElement::PopConvert((*items)[i]->Pop())->Pcr() == (*output)[i]
						&& CScalarIdent::PopConvert((*(*items)[i])[0]->Pop())->Pcr() == (*inputs)[i];
			}
		}
		CRefCount::SafeRelease(target);
		model->Release();
		source->Release();
		left->Release();
		right->Release();
		identities->Release();
		CRefCount::SafeRelease(parsed);
		if (!ok) return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_SetInputBindingsBuildJoin()
{
	// A checked sum can reach int8 max exactly, never one past it.
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp,
			"Input<t0>|RowNumber<a0 o0 r0>(Input<t1>)|t1 := t0;AttrsEmpty(a0);"
			"OrderEmpty(o0);OutputAttrs(a1,r0);ErrorFree(r0)"));
		if (!rule.Value()) return GPOS_FAILED;
		const auto *rank = (*rule->PfragTgt()->PopRoot()->Pdrgpsym())[2];
		CColRefArray *lc = nullptr, *rc = nullptr;
		CAutoRef<CExpression> left(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalLimit(mp, GPOS_NEW(mp) COrderSpec(mp), true, true, false),
			fix.PexprLogicalGet("rank_left", 1, &lc), CUtils::PexprScalarConstInt8(mp, 0),
			CUtils::PexprScalarConstInt8(mp, lint_max - 1)));
		for (ULONG count : {1U, 2U})
		{
			CAutoRef<CExpression> right(CUtils::PexprLimit(mp,
				fix.PexprLogicalGet("rank_right", 1, &rc), 0, count));
			CAutoRef<CExpression> input(PexprSetOpById(mp, COperator::EopLogicalUnionAll,
				left.Value(), lc, right.Value(), rc));
			if (CDSLConstraintChecker(mp).FRankInputAllowed(rule.Value(), rank, input.Value()) !=
				(count == 1)) return GPOS_FAILED;
		}
	}
	// Four production replacements, each with ordinary and permuted input maps.
	for (ULONG variant = 0; variant < 8; ++variant)
	{
		const BOOL difference = 0 != (variant & 4);
		const BOOL all = 0 != (variant & 2);
		const BOOL permuted = 0 != (variant & 1);
		const std::string rule = std::string(difference ? "Except" : "Intersect") +
								 (all ? "" : "*") + "<a0 s0 a1 a2>(Input<t0>,Input<t1>)|" +
								 (all ? "Proj<a9 s1>(" : "Proj*<a5 s1>(") +
								 (difference ? "AntiJoin"
								  : all		 ? "SemiJoin"
											 : "InnerJoin") +
								 "<p0 a3 a4>(" +
								 (all ? "RowNumber<a5 o0 r0>(Input<t2>),RowNumber<a6 o1 "
										"r1>(Input<t3>)))|"
									  : "Input<t2>,Input<t3>))|") +
								 "AttrsSub(a1,t0);AttrsSub(a2,t1);t2 := t0;t3 := t1;" +
								 (all ? "a5 := a1;a6 := "
										"a2;OrderEmpty(o0);OrderEmpty(o1);RankAttrs(a7,r0);"
										"RankAttrs(a8,r1);"
										"AttrsUnion(a3,a5,a7);AttrsUnion(a4,a6,a8);p0 := "
										"NullSafeEq(a3,a4);"
										"a9 := a5;s1 := s0;ErrorFree(r0);ErrorFree(r1)"
									  : "a3 := a1;a4 := a2;a5 := a1;s1 := s0;p0 := "
										"NullSafeEq(a3,a4)");
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		CDSLRule *prule = PdslruleParseLocal(mp, rule.c_str());
		CColRefArray *pdrgpcrLeft = nullptr, *pdrgpcrRight = nullptr;
		CExpression *pexprLeft = fix.PexprLogicalGet("intersect_left", 2, &pdrgpcrLeft);
		CExpression *pexprRight = fix.PexprLogicalGet("intersect_right", 2, &pdrgpcrRight);
		if (all)
		{
			pexprLeft = CUtils::PexprLimit(mp, pexprLeft, 0, 10);
			pexprRight = CUtils::PexprLimit(mp, pexprRight, 0, 10);
		}
		CExpression *pexprSource = PexprSetOpById(
			mp,
			difference
				? (all ? COperator::EopLogicalDifferenceAll : COperator::EopLogicalDifference)
				: (all ? COperator::EopLogicalIntersectAll : COperator::EopLogicalIntersect),
			pexprLeft, pdrgpcrLeft, pexprRight, pdrgpcrRight);
		CColRefArray *rightMap =
			(*CLogicalSetOp::PopConvert(pexprSource->Pop())->PdrgpdrgpcrInput())[1];
		if (permuted)
			rightMap->Swap(0, 1);
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		CDSLConstraintChecker checker(mp);
		CExpression *pexprTarget = nullptr;
		GPOS_UNITTEST_ASSERT(nullptr != prule);
		const BOOL matched = matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel);
		GPOS_UNITTEST_ASSERT(matched);
		const BOOL checked = checker.FCheck(prule, pmodel);
		GPOS_UNITTEST_ASSERT(checked);
		if (checked)
		{
			CDSLInstantiator instantiator(mp);
			pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		}
		if (all)
		{
			auto occurrence = [&]() {
				pexprSource->Pop()->AddRef();
				return GPOS_NEW(mp) CGroupExpression(mp, pexprSource->Pop(),
					GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr, false);
			};
			CAutoRef<CGroupExpression> origin(occurrence()), other(occurrence());
			CAutoRef<CExpression> first;
			for (auto *scope : {origin.Value(), origin.Value(), other.Value()})
			{
				CAutoRef<CDSLModel> next(GPOS_NEW(mp) CDSLModel(mp, scope));
				GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, next.Value()));
				GPOS_UNITTEST_ASSERT(checker.FCheck(prule, next.Value()));
				CDSLInstantiator build(mp, scope);
				CAutoRef<CExpression> result(build.PexprInstantiate(prule, next.Value()));
				GPOS_UNITTEST_ASSERT(result.Value() && !result->Matches(pexprTarget));
				if (!first.Value()) first = result.Reset();
				else GPOS_UNITTEST_ASSERT(result->Matches(first.Value()) == (scope == origin.Value()));
			}
		}
		CExpression *join = pexprTarget;
		while (nullptr != join && (COperator::EopLogicalProject == join->Pop()->Eopid() ||
								   COperator::EopLogicalGbAgg == join->Pop()->Eopid()))
			join = (*join)[0];
		const auto expectedJoin = difference ? COperator::EopLogicalLeftAntiSemiJoin
								  : all		 ? COperator::EopLogicalLeftSemiJoin
											 : COperator::EopLogicalInnerJoin;
		GPOS_UNITTEST_ASSERT(nullptr != join && expectedJoin == join->Pop()->Eopid());
		CExpressionArray *pdrgpexprConjuncts =
			nullptr == join ? nullptr : CPredicateUtils::PdrgpexprConjuncts(mp, (*join)[2]);
		BOOL fNullSafe = nullptr != pdrgpexprConjuncts &&
						 pdrgpexprConjuncts->Size() == pdrgpcrLeft->Size() + (all ? 1 : 0);
		for (ULONG ul = 0; fNullSafe && ul < pdrgpexprConjuncts->Size(); ul++)
		{
			fNullSafe = CPredicateUtils::FINDF((*pdrgpexprConjuncts)[ul]);
			CColRefSet *used = (*pdrgpexprConjuncts)[ul]->DeriveUsedColumns();
			fNullSafe = fNullSafe && used->Size() == 2;
			if (ul < pdrgpcrLeft->Size())
				fNullSafe = fNullSafe && used->FMember((*pdrgpcrLeft)[ul]) &&
							used->FMember((*rightMap)[ul]);
			else
				fNullSafe = fNullSafe &&
							COperator::EopLogicalSequenceProject == (*join)[0]->Pop()->Eopid() &&
							COperator::EopLogicalSequenceProject == (*join)[1]->Pop()->Eopid() &&
							used->IsDisjoint(pexprLeft->DeriveOutputColumns()) &&
							used->IsDisjoint(pexprRight->DeriveOutputColumns()) &&
							!used->IsDisjoint((*join)[0]->DeriveOutputColumns()) &&
							!used->IsDisjoint((*join)[1]->DeriveOutputColumns());
		}
		const BOOL ok = nullptr != pexprTarget &&
						(all ? (pexprTarget == join ||
								(COperator::EopLogicalProject == pexprTarget->Pop()->Eopid() &&
								 (*pexprTarget)[0] == join))
							 : COperator::EopLogicalGbAgg == pexprTarget->Pop()->Eopid()) &&
						fNullSafe &&
						pdrgpcrLeft->Size() + pdrgpcrRight->Size() + (all ? 2 : 0) ==
							(*join)[2]->DeriveUsedColumns()->Size();
		CRefCount::SafeRelease(pdrgpexprConjuncts);
		CRefCount::SafeRelease(pexprTarget);
		pmodel->Release();
		pexprSource->Release();
		pexprLeft->Release();
		pexprRight->Release();
		CRefCount::SafeRelease(prule);
		if (!ok)
			return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_GroupingSubsetPushesBelowDistinctUnion()
{
	return EresGroupingSubsetPushesBelowUnion(
		true, GPOPT_DSL_PUSH_GROUPING_BELOW_UNION_RULE);
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_GroupingSubsetPushesBelowUnionAll()
{
	return EresGroupingSubsetPushesBelowUnion(
		false, GPOPT_DSL_PUSH_GROUPING_BELOW_UNION_ALL_RULE);
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_DistinctUnionViewMatchesFullRowDedup()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_PUSH_DEDUP_BELOW_UNION_ALL_RULE);
	CExpression *pexprLeft = nullptr, *pexprRight = nullptr,
				*pexprUnionAll = nullptr;
	BuildTwoGetUnion(fix, false, &pexprLeft, &pexprRight, &pexprUnionAll);
	CLogicalSetOp *popUnionAll =
		CLogicalSetOp::PopConvert(pexprUnionAll->Pop());
	CExpression *pexprFullDedup = fix.PexprLogicalGbAgg(
		pexprUnionAll, popUnionAll->PdrgpcrOutput());

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	const BOOL fMatched = matcher.FMatch(
		prule->PfragSrc()->PopRoot(), pexprFullDedup, pmodel);
	GPOS_UNITTEST_ASSERT(fMatched);
	const BOOL fConstraints = fMatched && checker.FCheck(prule, pmodel);
	GPOS_UNITTEST_ASSERT(fConstraints);
	if (fConstraints)
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
		if (nullptr != pexprTarget &&
			COperator::EopLogicalUnion == pexprTarget->Pop()->Eopid() &&
			2 == pexprTarget->Arity() &&
			COperator::EopLogicalGbAgg ==
				(*pexprTarget)[0]->Pop()->Eopid() &&
			COperator::EopLogicalGbAgg ==
				(*pexprTarget)[1]->Pop()->Eopid())
		{
			CLogicalSetOp *popTarget =
				CLogicalSetOp::PopConvert(pexprTarget->Pop());
			eres = popTarget->PdrgpcrOutput()->Equals(
					   popUnionAll->PdrgpcrOutput())
				? GPOS_OK
				: GPOS_FAILED;
		}
	}
	if (GPOS_OK == eres)
	{
		CDSLModel *pmodelFixedPoint = GPOS_NEW(mp) CDSLModel(mp);
		CExpression *pexprFixedPoint = nullptr;
		if (matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprTarget,
						   pmodelFixedPoint) &&
			checker.FCheck(prule, pmodelFixedPoint))
		{
			CDSLInstantiator instantiator(mp);
			pexprFixedPoint =
				instantiator.PexprInstantiate(prule, pmodelFixedPoint);
		}
		eres = nullptr != pexprFixedPoint &&
			pexprFixedPoint->Matches(pexprTarget) &&
			COperator::EopLogicalGbAgg ==
				(*pexprFixedPoint)[0]->Pop()->Eopid() &&
			COperator::EopLogicalGbAgg !=
				(*(*pexprFixedPoint)[0])[0]->Pop()->Eopid()
			? GPOS_OK
			: GPOS_FAILED;
		CRefCount::SafeRelease(pexprFixedPoint);
		pmodelFixedPoint->Release();
	}

	// Grouping by a proper subset is not Union*: the same canonical rule must
	// not match it even though the native xform can optimize that wider domain.
	CColRefArray *pdrgpcrSubset = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrSubset->Append((*popUnionAll->PdrgpcrOutput())[0]);
	CExpression *pexprSubsetDedup =
		fix.PexprLogicalGbAgg(pexprUnionAll, pdrgpcrSubset);
	CDSLModel *pmodelSubset = GPOS_NEW(mp) CDSLModel(mp);
	if (matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSubsetDedup,
					 pmodelSubset))
	{
		eres = GPOS_FAILED;
	}

	pmodelSubset->Release();
	pexprSubsetDedup->Release();
	pdrgpcrSubset->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprFullDedup->Release();
	pexprUnionAll->Release();
	pexprLeft->Release();
	pexprRight->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_JoinDistributionRejectsDistinctUnion()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_JOIN_UNION_DISTRIBUTION_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CColRefArray *pdrgpcrLeft0 = nullptr, *pdrgpcrLeft1 = nullptr,
		*pdrgpcrOther = nullptr;
	CExpression *pexprLeft0 =
		fix.PexprLogicalGet("distinct_dist_l0", 2, &pdrgpcrLeft0);
	CExpression *pexprLeft1 =
		fix.PexprLogicalGet("distinct_dist_l1", 2, &pdrgpcrLeft1);
	CExpression *pexprOther =
		fix.PexprLogicalGet("distinct_dist_r", 2, &pdrgpcrOther);
	CExpression *pexprUnion = PexprSetOp(
		mp, true, pexprLeft0, pdrgpcrLeft0, pexprLeft1, pdrgpcrLeft1);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft0)[0], (*pdrgpcrOther)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprUnion, pexprOther, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	const BOOL fMatched = nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel);

	pmodel->Release();
	pexprJoin->Release();
	pexprUnion->Release();
	pexprOther->Release();
	pexprLeft0->Release();
	pexprLeft1->Release();
	CRefCount::SafeRelease(prule);
	return fMatched ? GPOS_FAILED : GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_LeftJoinDistributionBuildsFreshBranches()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_LEFT_JOIN_UNION_DISTRIBUTION_RULE);
	CColRefArray *pdrgpcrLeft0 = nullptr, *pdrgpcrLeft1 = nullptr,
		*pdrgpcrOther = nullptr;
	CExpression *pexprLeft0 =
		fix.PexprLogicalGet("loj_dist_l0", 2, &pdrgpcrLeft0);
	CExpression *pexprLeft1 =
		fix.PexprLogicalGet("loj_dist_l1", 2, &pdrgpcrLeft1);
	CExpression *pexprOther =
		fix.PexprLogicalGet("loj_dist_r", 2, &pdrgpcrOther);
	CExpression *pexprUnion = PexprSetOp(
		mp, false, pexprLeft0, pdrgpcrLeft0, pexprLeft1, pdrgpcrLeft1);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft0)[0], (*pdrgpcrOther)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalLeftOuterJoin(pexprUnion, pexprOther, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	if (nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel) &&
		checker.FCheck(prule, pmodel))
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr != pexprTarget &&
			COperator::EopLogicalUnionAll == pexprTarget->Pop()->Eopid() &&
			2 == pexprTarget->Arity() &&
			COperator::EopLogicalLeftOuterJoin ==
				(*pexprTarget)[0]->Pop()->Eopid() &&
			COperator::EopLogicalLeftOuterJoin ==
				(*pexprTarget)[1]->Pop()->Eopid())
		{
			CExpression *pexprJoin0 = (*pexprTarget)[0];
			CExpression *pexprJoin1 = (*pexprTarget)[1];
			CLogicalSetOp *popTarget =
				CLogicalSetOp::PopConvert(pexprTarget->Pop());
			CColRefArray *pdrgpcrSourceOutput =
				pexprJoin->DeriveOutputColumns()->Pdrgpcr(mp);
			const BOOL fPredicatesBound =
				pexprJoin0->DeriveOutputColumns()->ContainsAll(
					(*pexprJoin0)[2]->DeriveUsedColumns()) &&
				pexprJoin1->DeriveOutputColumns()->ContainsAll(
					(*pexprJoin1)[2]->DeriveUsedColumns());
			const BOOL fFreshRepeatedInput =
				!(*pexprJoin1)[1]->DeriveOutputColumns()->FMember(
					(*pdrgpcrOther)[0]) &&
				!(*pexprJoin1)[1]->DeriveOutputColumns()->FMember(
					(*pdrgpcrOther)[1]);
			eres = CColRef::Equals(popTarget->PdrgpcrOutput(),
								 pdrgpcrSourceOutput) &&
					   fPredicatesBound && fFreshRepeatedInput
				? GPOS_OK
				: GPOS_FAILED;
			pdrgpcrSourceOutput->Release();
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprJoin->Release();
	pexprUnion->Release();
	pexprOther->Release();
	pexprLeft0->Release();
	pexprLeft1->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_JoinDistributionBuildsFreshBranches()
{
	for (BOOL mapped : {false, true})
	{
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);
		CDSLRule *prule =
			PdslruleParseLocal(mp, mapped ?
				"InnerJoin<p0 a0 a1>(Union<a2 s0 a3 a4>(Input<t0>,Input<t1>),Input<t2>)|"
				"Union<a6 s1 a6 a6>("
				"InnerJoin<p1 a7 a8>(Proj<a9 s2>(Input<t3>),Input<t4>),"
				"InnerJoin<p1 a7 a8>(Proj<a10 s2>(Input<t5>),Input<t4>))|"
				"t3:=t0;t5:=t1;t4:=t2;p1:=p0;a7:=a0;a8:=a1;"
				"a9:=a3;a10:=a4;s2:=s0;OutputAttrs(a5,t2);"
				"AttrsUnion(a6,a2,a5);SchemaFromAttrs(s1,a6);"
				"AttrsSub(a0,a2);AttrsSub(a1,t2);"
				"ErrorFree(p0);Deterministic(p0);ErrorFree(t2);Deterministic(t2)"
				: GPOPT_DSL_JOIN_UNION_DISTRIBUTION_RULE);
		CColRefArray *pdrgpcrLeft0 = nullptr, *pdrgpcrLeft1 = nullptr,
			*pdrgpcrOther = nullptr;
		CExpression *pexprLeft0 =
			fix.PexprLogicalGet("dist_l0", 2, &pdrgpcrLeft0);
		CExpression *pexprLeft1 =
			fix.PexprLogicalGet("dist_l1", 2, &pdrgpcrLeft1);
		CExpression *pexprOther =
			fix.PexprLogicalGet("dist_r", 2, &pdrgpcrOther);
		CExpression *pexprUnion = PexprSetOp(
			mp, false, pexprLeft0, pdrgpcrLeft0, pexprLeft1, pdrgpcrLeft1);
		CExpression *pexprPred =
			fix.PexprEqPred((*pdrgpcrLeft0)[0], (*pdrgpcrOther)[0]);
		CExpression *pexprJoin =
			fix.PexprLogicalInnerJoin(pexprUnion, pexprOther, pexprPred);
		pexprPred->Release();

		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		CDSLConstraintChecker checker(mp);
		CExpression *pexprTarget = nullptr;
		GPOS_RESULT eres = GPOS_FAILED;
		GPOS_UNITTEST_ASSERT(nullptr != prule);
		GPOS_UNITTEST_ASSERT(
			matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel));
		GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
		if (nullptr != prule)
		{
			auto entry = [&](CExpression *leaf) {
				leaf->Pop()->AddRef();
				return GPOS_NEW(mp) CGroupExpression(mp, leaf->Pop(),
					GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr, false);
			};
			CAutoRef<CGroupExpression> origin(entry(pexprLeft0)), other(entry(pexprLeft1));
			CDSLInstantiator instantiator(mp, origin.Value());
			pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
			GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
			if (nullptr != pexprTarget &&
				COperator::EopLogicalUnionAll == pexprTarget->Pop()->Eopid() &&
				2 == pexprTarget->Arity() &&
				COperator::EopLogicalInnerJoin ==
					(*pexprTarget)[0]->Pop()->Eopid() &&
				COperator::EopLogicalInnerJoin ==
					(*pexprTarget)[1]->Pop()->Eopid())
			{
				CExpression *pexprJoin0 = (*pexprTarget)[0];
				CExpression *pexprJoin1 = (*pexprTarget)[1];
				CLogicalSetOp *popTarget =
					CLogicalSetOp::PopConvert(pexprTarget->Pop());
				CColRefArray *pdrgpcrSourceOutput =
					pexprJoin->DeriveOutputColumns()->Pdrgpcr(mp);
				const BOOL fPredicatesBound =
					pexprJoin0->DeriveOutputColumns()->ContainsAll(
						(*pexprJoin0)[2]->DeriveUsedColumns()) &&
					pexprJoin1->DeriveOutputColumns()->ContainsAll(
						(*pexprJoin1)[2]->DeriveUsedColumns());
				const BOOL fFreshRepeatedInput =
					!(*pexprJoin1)[1]->DeriveOutputColumns()->FMember(
						(*pdrgpcrOther)[0]) &&
					!(*pexprJoin1)[1]->DeriveOutputColumns()->FMember(
						(*pdrgpcrOther)[1]);
				eres = CColRef::Equals(popTarget->PdrgpcrOutput(),
									 pdrgpcrSourceOutput) &&
					   fPredicatesBound && fFreshRepeatedInput
					? GPOS_OK
					: GPOS_FAILED;
				CColRefArray *second = (*popTarget->PdrgpdrgpcrInput())[1];
				// Another binding of this join can reuse these ports. A different
				// memo expression or a standalone rewrite needs independent names.
				for (auto *scope : {origin.Value(), other.Value(),
									static_cast<CGroupExpression *>(nullptr)})
				{
					CDSLInstantiator next(mp, scope);
					CAutoRef<CExpression> copy(next.PexprInstantiate(prule, pmodel));
					GPOS_UNITTEST_ASSERT(copy.Value() && copy.Value() != pexprTarget);
					auto *set = CLogicalSetOp::PopConvert(copy->Pop());
					auto *ports = (*set->PdrgpdrgpcrInput())[1];
					GPOS_UNITTEST_ASSERT(CColRef::Equals(ports, second) == (scope == origin.Value()));
				}
				for (ULONG i = 0; i < second->Size(); ++i)
				{
					GPOS_UNITTEST_ASSERT(pexprJoin1->DeriveOutputColumns()->FMember((*second)[i]));
					for (ULONG j = 0; j < pdrgpcrSourceOutput->Size(); ++j)
						GPOS_UNITTEST_ASSERT((*second)[i] != (*pdrgpcrSourceOutput)[j]);
				}
				pdrgpcrSourceOutput->Release();
			}
		}

		CRefCount::SafeRelease(pexprTarget);
		pmodel->Release();
		pexprJoin->Release();
		pexprUnion->Release();
		pexprOther->Release();
		pexprLeft0->Release();
		pexprLeft1->Release();
		CRefCount::SafeRelease(prule);
		if (GPOS_OK != eres) return eres;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_MatchAndDistinctGate()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *pruleAll =
		PdslruleParseLocal(mp, GPOPT_DSL_UNION_IDENTITY_RULE, EDslSyntax::Compat);
	CDSLRule *pruleDistinct =
		PdslruleParseLocal(mp, GPOPT_DSL_UNION_DISTINCT_RULE, EDslSyntax::Compat);
	CExpression *pexprLeft = nullptr, *pexprRight = nullptr, *pexprAll = nullptr;
	BuildTwoGetUnion(fix, false, &pexprLeft, &pexprRight, &pexprAll);
	CDSLMatcher matcher(mp);
	CDSLModel *pmodelAll = GPOS_NEW(mp) CDSLModel(mp);
	CDSLModel *pmodelWrong = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_RESULT eres =
		(nullptr != pruleAll && nullptr != pruleDistinct &&
		 matcher.FMatch(pruleAll->PfragSrc()->PopRoot(), pexprAll, pmodelAll) &&
		 pmodelAll->PdrgpexprUnionBindings() &&
		 1 == pmodelAll->PdrgpexprUnionBindings()->Size() &&
		 !pmodelWrong->PdrgpexprUnionBindings() &&
		 !matcher.FMatch(pruleDistinct->PfragSrc()->PopRoot(), pexprAll,
						 pmodelWrong))
		? GPOS_OK
		: GPOS_FAILED;
	pmodelWrong->Release();
	pmodelAll->Release();
	pexprAll->Release();
	pexprLeft->Release();
	pexprRight->Release();
	CRefCount::SafeRelease(pruleAll);
	CRefCount::SafeRelease(pruleDistinct);
	return eres;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_NarySetOpUsesAssociativeView()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_UNION_OUTPUT_DEDUP_RULE);
	CColRefArray *pdrgpcr0 = nullptr, *pdrgpcr1 = nullptr, *pdrgpcr2 = nullptr;
	CExpression *pexpr0 = fix.PexprLogicalGet("u0", 2, &pdrgpcr0);
	CExpression *pexpr1 = fix.PexprLogicalGet("u1", 1, &pdrgpcr1);
	CExpression *pexpr2 = fix.PexprLogicalGet("u2", 2, &pdrgpcr2);
	CColRef2dArray *pdrgpdrgpcr = GPOS_NEW(mp) CColRef2dArray(mp);
	pdrgpdrgpcr->Append(PdrgpcrCopy(mp, pdrgpcr0));
	// The second arm reads (x,x); the third reads two different columns.
	CColRefArray *second = PdrgpcrCopy(mp, pdrgpcr1);
	second->Append((*pdrgpcr1)[0]);
	pdrgpdrgpcr->Append(second);
	pdrgpdrgpcr->Append(PdrgpcrCopy(mp, pdrgpcr2));
	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	pexpr0->AddRef(); pdrgpexpr->Append(pexpr0);
	pexpr1->AddRef(); pdrgpexpr->Append(pexpr1);
	pexpr2->AddRef(); pdrgpexpr->Append(pexpr2);
	CExpression *pexprNary = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalUnion(
			mp, PdrgpcrCopy(mp, pdrgpcr0), pdrgpdrgpcr), pdrgpexpr);
	CAutoRef<CDSLRule> nested(PdslruleParseLocal(mp,
		"Union*<a0 s0 a1 a2>(Input<t0>,Union<a2 s1 a3 a4>(Input<t1>,Input<t2>))|"
		"Proj*<a7 s3>(Union<a8 s4 a9 a10>(Input<t4>,Union<a10 s5 a11 a12>(Input<t5>,Input<t6>)))|"
		"t4 := t0;t5 := t1;t6 := t2;a7 := a0;s3 := s0;a8 := a0;s4 := s0;"
		"a9 := a1;a10 := a2;s5 := s1;a11 := a3;a12 := a4"));
	GPOS_UNITTEST_ASSERT(nullptr != nested.Value());
	CDSLRulePrefixIndex index(mp);
	index.Insert(nested.Value(), 0, COperator::EopLogicalUnion);
	CAutoRef<CDSLRuleArray> candidates(index.PdrgpruleCandidates(mp, pexprNary));
	GPOS_UNITTEST_ASSERT(1 == candidates->Size());
	// Only the second memo alternative of the last arm has the required UNION.
	CEngine engine(mp);
	CAutoRef<CExpression> yes(CUtils::PexprScalarConstBool(mp, true));
	auto emptyArm = [&](CColRefArray *columns) {
		return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(
			mp, PdrgpcrCopy(mp, columns), GPOS_NEW(mp) IDatum2dArray(mp)));
	};
	CAutoRef<CExpression> empty(emptyArm(pdrgpcr2));
	CAutoRef<CExpression> select(fix.PexprLogicalSelect(empty.Value(), yes.Value()));
	CAutoRef<CExpression> last(PexprSetOp(mp, false, empty.Value(), pdrgpcr2, empty.Value(), pdrgpcr2));
	CGroup *lastGroup = engine.PgroupInsert(nullptr, select.Value(), CXform::ExfInvalid, nullptr, false);
	GPOS_UNITTEST_ASSERT(lastGroup == engine.PgroupInsert(lastGroup, last.Value(), CXform::ExfInvalid, nullptr, false));
	CAutoRef<CExpression> middle(emptyArm(pdrgpcr1));
	CAutoRef<CExpression> middleSelect(fix.PexprLogicalSelect(middle.Value(), yes.Value()));
	CAutoRef<CExpression> middleUnion(PexprSetOp(mp, false, middle.Value(), pdrgpcr1, middle.Value(), pdrgpcr1));
	CGroup *middleGroup = engine.PgroupInsert(nullptr, middleSelect.Value(), CXform::ExfInvalid, nullptr, false);
	// UNION* can appear later as a full-row dedup over a new UNION ALL alternative.
	CAutoRef<CDSLRule> distinct(PdslruleParseLocal(mp, unionDedupRule));
	GPOS_UNITTEST_ASSERT(distinct.Value());
	CDSLRulePrefixIndex routed(mp);
	routed.Insert(distinct.Value(), 0, COperator::EopLogicalGbAgg);
	CAutoRef<CExpression> dedup(fix.PexprLogicalGbAgg(middleSelect.Value(), pdrgpcr1));
	auto *agg = CEngine::PgexprFirst(engine.PgroupInsert(
		nullptr, dedup.Value(), CXform::ExfInvalid, nullptr, false));
	auto matchesUnion = [&]() {
		CAutoRef<CExpressionArray> trees(routed.PdrgpexprBindings(mp, agg));
		for (ULONG i = 0; i < trees->Size(); ++i)
		{
			auto *tree = (*trees.Value())[i];
			CAutoRef<CDSLRuleArray> hits(routed.PdrgpruleCandidates(mp, tree));
			if (!hits->Size()) continue;
			auto *decision = CDSLRuleEngine::Instance()->PdecisionEvaluate(mp, distinct.Value(), tree);
			const BOOL ready = nullptr != decision->PexprTarget();
			GPOS_DELETE(decision);
			if (ready) return true;
		}
		return false;
	};
	GPOS_UNITTEST_ASSERT(!matchesUnion());
	GPOS_UNITTEST_ASSERT(middleGroup == engine.PgroupInsert(middleGroup, middleUnion.Value(), CXform::ExfInvalid, nullptr, false));
	GPOS_UNITTEST_ASSERT(matchesUnion());
	pexprNary->Pop()->AddRef();
	middleSelect->AddRef();
	select->AddRef();
	CAutoRef<CExpression> flat(GPOS_NEW(mp) CExpression(mp, pexprNary->Pop(),
		emptyArm(pdrgpcr0), middleSelect.Value(), select.Value()));
	CGroupExpression *root = CEngine::PgexprFirst(engine.PgroupInsert(nullptr, flat.Value(), CXform::ExfInvalid, nullptr, false));
	CAutoRef<CDSLRule> deeper(PdslruleParseLocal(mp,
		"Union*<a0 s0 a1 a2>(Input<t0>,Union<a2 s1 a3 a4>(Input<t1>,"
		"Union<a4 s2 a5 a6>(Input<t2>,Input<t3>)))|Proj*<a7 s3>(Union<a8 s4 a9 a10>("
		"Input<t4>,Union<a10 s5 a11 a12>(Input<t5>,Union<a12 s6 a13 a14>(Input<t6>,Input<t7>))))|"
		"t4 := t0;t5 := t1;t6 := t2;t7 := t3;a7 := a0;s3 := s0;a8 := a0;s4 := s0;"
		"a9 := a1;a10 := a2;s5 := s1;a11 := a3;a12 := a4;s6 := s2;a13 := a5;a14 := a6"));
	GPOS_UNITTEST_ASSERT(nullptr != deeper.Value());
	CDSLRulePrefixIndex deepIndex(mp);
	deepIndex.Insert(deeper.Value(), 0, COperator::EopLogicalUnion);
	deepIndex.Insert(prule, 1, COperator::EopLogicalUnion);
	CAutoRef<CExpressionArray> trees(deepIndex.PdrgpexprBindings(mp, root));
	CDSLMatcher matcher(mp);
	BOOL found = false, opaqueMiddle = false;
	for (ULONG i = 0; i < trees->Size(); ++i)
	{
		CExpression *tree = (*trees.Value())[i];
		GPOS_UNITTEST_ASSERT(tree->Pgexpr() == root && 3 == tree->Arity());
		GPOS_UNITTEST_ASSERT((*tree)[1]->Pgexpr()->Pgroup() == (*root)[1]);
		opaqueMiddle |= COperator::EopLogicalUnionAll == (*tree)[1]->Pop()->Eopid();
		if (COperator::EopLogicalUnionAll == (*tree)[2]->Pop()->Eopid())
		{
			CAutoRef<CDSLRuleArray> hits(deepIndex.PdrgpruleCandidates(mp, tree));
			CAutoRef<CDSLModel> bindings(GPOS_NEW(mp) CDSLModel(mp));
			found |= 2 == hits->Size() && (*hits.Value())[0] == deeper.Value() &&
				matcher.FMatch(deeper->PfragSrc()->PopRoot(), tree, bindings.Value());
		}
	}
	GPOS_UNITTEST_ASSERT(found && opaqueMiddle);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	std::string slice;
	std::string sliceError;
	GPOS_RESULT eres = GPOS_FAILED;
	CAutoRef<CExpression> view(CDSLMatchView::PexprBinarySetOp(mp, pexprNary));
	CLogicalSetOp *tail = CLogicalSetOp::PopConvert((*view.Value())[1]->Pop());
	CExpression *first = (*(*view.Value())[1])[0];
	BOOL named = CColRef::Equals(tail->PdrgpcrOutput(), (*tail->PdrgpdrgpcrInput())[0]) &&
		COperator::EopLogicalProject == first->Pop()->Eopid() && 2 == (*first)[1]->Arity();
	for (ULONG i = 0; named && i < 2; ++i)
	{
		CExpression *item = (*(*first)[1])[i];
		named = CScalarProjectElement::PopConvert(item->Pop())->Pcr() == (*tail->PdrgpcrOutput())[i] &&
			CScalarIdent::PopConvert((*item)[0]->Pop())->Pcr() == (*pdrgpcr1)[0];
	}
	if (named && !CUtils::FHasDuplicates(tail->PdrgpcrOutput()) && nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprNary, pmodel) &&
		checker.FCheck(prule, pmodel) &&
		CDSLPlanTemplate::FSlice(mp, pexprNary, "r",
			{"r/0", "r/1", "r/2"}, &slice, &sliceError) &&
		slice == "Union*<a3 s1 a4 a5>(Input<t0>,Union<a0 s0 a1 a2>(Input<t1>,Input<t2>))")
	{
		CDSLInstantiator inst(mp);
		pexprTarget = inst.PexprInstantiate(prule, pmodel);
		if (nullptr != pexprTarget &&
			COperator::EopLogicalGbAgg == pexprTarget->Pop()->Eopid() &&
			COperator::EopLogicalUnionAll ==
				(*pexprTarget)[0]->Pop()->Eopid() &&
			3 == (*pexprTarget)[0]->Arity())
		{
			CLogicalSetOp *popSource =
				CLogicalSetOp::PopConvert(pexprNary->Pop());
			CLogicalSetOp *popTarget = CLogicalSetOp::PopConvert(
				(*pexprTarget)[0]->Pop());
			eres = CColRef::Equals(popSource->PdrgpcrOutput(),
								 popTarget->PdrgpcrOutput()) &&
				CColRef::Equals((*popSource->PdrgpdrgpcrInput())[0],
							   (*popTarget->PdrgpdrgpcrInput())[0]) &&
				CColRef::Equals((*popSource->PdrgpdrgpcrInput())[1],
							   (*popTarget->PdrgpdrgpcrInput())[1]) &&
				CColRef::Equals((*popSource->PdrgpdrgpcrInput())[2],
							   (*popTarget->PdrgpdrgpcrInput())[2])
				? GPOS_OK
				: GPOS_FAILED;
		}
	}
	// Constructor probe only. A second read of the third input must be fresh
	// even after the two inline occurrence slots have been filled.
	{
		CAutoRef<CDSLRule> repeat(PdslruleParseLocal(mp,
			"Union*<a0 s0 a1 a2>(Input<t0>,Union<a2 s1 a3 a4>(Input<t1>,Input<t2>))|"
			"Union<a8 s4 a9 a10>(Input<t4>,Union<a10 s5 a11 a12>(Input<t5>,"
			"Union<a12 s6 a12 a12>(Input<t6>,Input<t7>)))|"
			"t4 := t0;t5 := t1;t6 := t2;t7 := t2;a8 := a0;s4 := s0;"
			"a9 := a1;a10 := a2;s5 := s1;a11 := a3;a12 := a4;SchemaFromAttrs(s6,a12)"));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(repeat.Value() && CDSLMatcher(mp, repeat.Value()).FMatch(
			repeat->PfragSrc()->PopRoot(), pexprNary, model.Value()) && checker.FCheck(repeat.Value(), model.Value()));
		CDSLTargetInputOriginArray origins;
		CAutoRef<CExpression> built(CDSLInstantiator(mp).PexprInstantiate(repeat.Value(), model.Value(), &origins));
		// The nested target becomes a flat four-arm UNION ALL.
		GPOS_UNITTEST_ASSERT(built.Value() && built->Arity() == 4 && origins.size() == 4);
		auto *original = (*built.Value())[2];
		auto *copy = (*built.Value())[3];
		GPOS_UNITTEST_ASSERT(original == pexpr2 && copy != original &&
			original->DeriveOutputColumns()->IsDisjoint(copy->DeriveOutputColumns()) &&
			origins[3].m_template_path == "r/1/1/1" && origins[3].m_expression_path == "r/3");
	}

	// A captured suffix can also be an operand of a different target SetOp.
	// Check the built operator and its positional contract independently of
	// the rule's semantics. These constructor probes are never registered.
	for (const std::string op : {"Union", "Intersect", "Except"})
	{
		const BOOL tailFirst = op == "Union";
		const std::string text = "Union*<a0 s0 a1 a2>(Input<t0>,Input<t1>)|" + op +
			"<a3 s1 a4 a5>(Input<t2>,Input<t3>)|" +
			(tailFirst ? "t2:=t1;t3:=t0;a3:=a2;SchemaFromAttrs(s1,a2);a4:=a2;a5:=a1" :
					 "t2:=t0;t3:=t1;a3:=a0;s1:=s0;a4:=a1;a5:=a2");
		CAutoRef<CDSLRule> probe(PdslruleParseLocal(mp, text.c_str()));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		if (!probe.Value() || !matcher.FMatch(probe->PfragSrc()->PopRoot(), pexprNary, model.Value()) ||
			!checker.FCheck(probe.Value(), model.Value()))
		{
			eres = GPOS_FAILED;
			break;
		}
		CDSLInstantiator inst(mp);
		CAutoRef<CExpression> target(inst.PexprInstantiate(probe.Value(), model.Value()));
		if (!target.Value() || 2 != target->Arity() ||
			COperator::EopLogicalUnionAll != (*target.Value())[tailFirst ? 0 : 1]->Pop()->Eopid())
		{
			eres = GPOS_FAILED;
			break;
		}
		CLogicalSetOp *set = CLogicalSetOp::PopConvert(target->Pop());
		if (!CColRef::Equals(set->PdrgpcrOutput(), (*set->PdrgpdrgpcrInput())[0]))
		{
			eres = GPOS_FAILED;
			break;
		}
	}
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprNary->Release();
	pexpr0->Release(); pexpr1->Release(); pexpr2->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

static GPOS_RESULT
EresInstantiateSimpleUnion(BOOL fSwap)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, fSwap ? GPOPT_DSL_UNION_SWAP_RULE
				  : GPOPT_DSL_UNION_IDENTITY_RULE, EDslSyntax::Compat);
	CExpression *pexprLeft = nullptr, *pexprRight = nullptr, *pexprSource = nullptr;
	BuildTwoGetUnion(fix, false, &pexprLeft, &pexprRight, &pexprSource);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	if (nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel))
	{
		CDSLInstantiator inst(mp);
		pexprTarget = inst.PexprInstantiate(prule, pmodel);
		if (nullptr != pexprTarget &&
			COperator::EopLogicalUnionAll == pexprTarget->Pop()->Eopid())
		{
			CLogicalSetOp *popSource =
				CLogicalSetOp::PopConvert(pexprSource->Pop());
			CLogicalSetOp *popTarget =
				CLogicalSetOp::PopConvert(pexprTarget->Pop());
			CColRefArray *left = (*popSource->PdrgpdrgpcrInput())[0];
			CColRefArray *right = (*popSource->PdrgpdrgpcrInput())[1];
			BOOL valid = fSwap
				? FReorderedScanInputs(pexprTarget, pexprLeft, pexprRight, left, right)
				: CColRef::Equals((*popTarget->PdrgpdrgpcrInput())[0], left) &&
				  CColRef::Equals((*popTarget->PdrgpdrgpcrInput())[1], right) &&
				  (*pexprTarget)[0] == pexprLeft && (*pexprTarget)[1] == pexprRight;
			eres = valid && CColRef::Equals(popTarget->PdrgpcrOutput(), popSource->PdrgpcrOutput())
				? GPOS_OK : GPOS_FAILED;
		}
	}
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprSource->Release(); pexprLeft->Release(); pexprRight->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_InstantiatePreservesColumnMaps()
{
	return EresInstantiateSimpleUnion(false);
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_OutputBindingBuildsFullRowDedup()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_UNION_OUTPUT_DEDUP_RULE);
	CExpression *pexprLeft = nullptr, *pexprRight = nullptr,
				*pexprSource = nullptr;
	BuildTwoGetUnion(fix, true, &pexprLeft, &pexprRight, &pexprSource);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	if (nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel) &&
		checker.FCheck(prule, pmodel))
	{
		CDSLSymbolArray *pdrgpsymSource =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CLogicalSetOp *popSource =
			CLogicalSetOp::PopConvert(pexprSource->Pop());
		const BOOL fBound = 2 == pdrgpsymSource->Size() &&
			pmodel->PdrgpcrAttrs((*pdrgpsymSource)[0]) ==
				popSource->PdrgpcrOutput() &&
			pmodel->PdrgpcrSchema((*pdrgpsymSource)[1]) ==
				popSource->PdrgpcrOutput();

		CDSLInstantiator inst(mp);
		pexprTarget = inst.PexprInstantiate(prule, pmodel);
		if (fBound && nullptr != pexprTarget &&
			COperator::EopLogicalGbAgg == pexprTarget->Pop()->Eopid() &&
			COperator::EopLogicalUnionAll == (*pexprTarget)[0]->Pop()->Eopid())
		{
			CLogicalGbAgg *popAgg =
				CLogicalGbAgg::PopConvert(pexprTarget->Pop());
			CLogicalSetOp *popUnionAll =
				CLogicalSetOp::PopConvert((*pexprTarget)[0]->Pop());
			eres = popAgg->Pdrgpcr()->Equals(popSource->PdrgpcrOutput()) &&
				popUnionAll->PdrgpcrOutput()->Equals(
					popSource->PdrgpcrOutput())
			? GPOS_OK
			: GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprSource->Release();
	pexprLeft->Release();
	pexprRight->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_SwapsBranchesByConstraints()
{
	return EresInstantiateSimpleUnion(true);
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_RejectsRemapAcrossOptimizerGbAgg()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_UNION_SWAP_RULE, EDslSyntax::Compat);
	CColRefArray *pdrgpcr0 = nullptr, *pdrgpcr1 = nullptr;
	CExpression *pexprGet0 = fix.PexprLogicalGet("ugb0", 1, &pdrgpcr0);
	CExpression *pexprGet1 = fix.PexprLogicalGet("ugb1", 1, &pdrgpcr1);

	CExpression *rgpexprGet[2] = {pexprGet0, pexprGet1};
	CColRefArray *rgpdrgpcr[2] = {pdrgpcr0, pdrgpcr1};
	CExpression *rgpexprAgg[2] = {nullptr, nullptr};
	for (ULONG ul = 0; ul < 2; ul++)
	{
		rgpdrgpcr[ul]->AddRef();
		rgpdrgpcr[ul]->AddRef();
		rgpexprGet[ul]->AddRef();
		rgpexprAgg[ul] = GPOS_NEW(mp) CExpression(
			mp,
			GPOS_NEW(mp) CLogicalGbAgg(
				mp, rgpdrgpcr[ul], rgpdrgpcr[ul],
				COperator::EgbaggtypeGlobal),
			rgpexprGet[ul],
			GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CScalarProjectList(mp),
				GPOS_NEW(mp) CExpressionArray(mp)));
	}

	CExpression *pexprSource = PexprSetOp(
		mp, false, rgpexprAgg[0], pdrgpcr0, rgpexprAgg[1], pdrgpcr1);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	if (nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel))
	{
		CDSLInstantiator inst(mp);
		pexprTarget = inst.PexprInstantiate(prule, pmodel);
		eres = nullptr == pexprTarget ? GPOS_OK : GPOS_FAILED;
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprSource->Release();
	rgpexprAgg[0]->Release();
	rgpexprAgg[1]->Release();
	pexprGet0->Release();
	pexprGet1->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

static GPOS_RESULT
EresCorpusProjectRule(BOOL fDistinctProjects)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, fDistinctProjects ? GPOPT_DSL_UNION_CORPUS_DEDUP_RULE
						 : GPOPT_DSL_UNION_CORPUS_PROJ_RULE, EDslSyntax::Compat);
	CColRefArray *pdrgpcr0 = nullptr, *pdrgpcr1 = nullptr;
	CExpression *pexprGet0 = fix.PexprLogicalGet("cp0", 1, &pdrgpcr0);
	CExpression *pexprGet1 = fix.PexprLogicalGet("cp1", 1, &pdrgpcr1);
	// Use real aliases: compute-scalar must not redefine a pass-through column.
	if (!fDistinctProjects)
	{
		pexprGet0->AddRef();
		pexprGet1->AddRef();
	}
	CExpression *pexprChild0 = fDistinctProjects
		? fix.PexprLogicalGbAgg(pexprGet0, pdrgpcr0)
		: CUtils::PexprAddProjection(
			mp, pexprGet0, CUtils::PexprScalarIdent(mp, (*pdrgpcr0)[0]));
	CExpression *pexprChild1 = fDistinctProjects
		? fix.PexprLogicalGbAgg(pexprGet1, pdrgpcr1)
		: CUtils::PexprAddProjection(
			mp, pexprGet1, CUtils::PexprScalarIdent(mp, (*pdrgpcr1)[0]));
	CExpression *pexprSource = PexprSetOp(
		mp, false, pexprChild0, pdrgpcr0, pexprChild1, pdrgpcr1);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	if (nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel) &&
		checker.FCheck(prule, pmodel))
	{
		CDSLInstantiator inst(mp);
		pexprTarget = inst.PexprInstantiate(prule, pmodel);
		COperator::EOperatorId eopidChild = fDistinctProjects
			? COperator::EopLogicalGbAgg : COperator::EopLogicalProject;
		eres = nullptr != pexprTarget &&
			COperator::EopLogicalUnionAll == pexprTarget->Pop()->Eopid() &&
			eopidChild == (*pexprTarget)[0]->Pop()->Eopid() &&
			eopidChild == (*pexprTarget)[1]->Pop()->Eopid()
			? GPOS_OK : GPOS_FAILED;
		if (GPOS_OK == eres && !fDistinctProjects)
		{
			// The two independently matched project lists must not collapse to the
			// last one recorded in the model.
			eres = (*(*pexprTarget)[0])[1] == (*pexprChild0)[1] &&
					(*(*pexprTarget)[1])[1] == (*pexprChild1)[1]
				? GPOS_OK : GPOS_FAILED;
		}
	}
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprSource->Release();
	pexprChild0->Release(); pexprChild1->Release();
	pexprGet0->Release(); pexprGet1->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_CorpusTwoProjects()
{
	return EresCorpusProjectRule(false);
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_CorpusNestedDistinctProjects()
{
	return EresCorpusProjectRule(true);
}

static GPOS_RESULT
EresSharedBranchesUseCTE(const CHAR *text)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CWStringDynamic error(mp);
	CDSLRule *prule = CDSLRuleParser::PdslruleParse(mp, text, "EQ", &error);
	if (nullptr == prule)
		GPOS_TRACE_FORMAT("shared input parse failed: %ls", error.GetBuffer());
	CDSLRule *pruleInline =
		PdslruleParseLocal(mp, GPOPT_DSL_INLINE_CTE_CONSUMER_RULE);
	CDSLRule *pruleAnchor = PdslruleParseLocal(
		mp, "CTEAnchor(Input<t0>)|Input<t1>|t1 := t0");
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	if (nullptr == prule || nullptr == pruleInline || nullptr == pruleAnchor)
	{
		CRefCount::SafeRelease(pruleAnchor);
		CRefCount::SafeRelease(pruleInline);
		CRefCount::SafeRelease(prule);
		return GPOS_FAILED;
	}
	// Memo property derivation needs comparison metadata available for int4.
	auto *columns = GPOS_NEW(mp) CColRefArray(mp);
	columns->Append(fix.PcrCreateInt4("shared"));
	auto *input = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp)
		CLogicalConstTableGet(mp, columns, GPOS_NEW(mp) IDatum2dArray(mp)));
	CExpression *pexprSource = fix.PexprLogicalGbAgg(input, columns);
	input->Release();
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	if (nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel) &&
		checker.FCheck(prule, pmodel))
	{
		CDSLInstantiator instantiator(mp);
		CDSLTargetInputOriginArray origins;
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel, &origins);
		GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
		CExpression *pexprUnion = nullptr == pexprTarget
			? nullptr
			: (*pexprTarget)[0];
		if (nullptr != pexprUnion &&
			COperator::EopLogicalCTEAnchor == pexprTarget->Pop()->Eopid() &&
			COperator::EopLogicalUnionAll == pexprUnion->Pop()->Eopid() &&
			COperator::EopLogicalCTEConsumer == (*pexprUnion)[0]->Pop()->Eopid() &&
			COperator::EopLogicalCTEConsumer == (*pexprUnion)[1]->Pop()->Eopid())
		{
			const ULONG id =
				CLogicalCTEAnchor::PopConvert(pexprTarget->Pop())->Id();
			eres = id == CLogicalCTEConsumer::PopConvert(
					(*pexprUnion)[0]->Pop())->UlCTEId() &&
				id == CLogicalCTEConsumer::PopConvert(
					(*pexprUnion)[1]->Pop())->UlCTEId() &&
				!(*pexprUnion)[0]->DeriveOutputColumns()->Equals(
					(*pexprUnion)[1]->DeriveOutputColumns())
				? GPOS_OK
				: GPOS_FAILED;
		}
		GPOS_UNITTEST_ASSERT(GPOS_OK == eres);
		if (GPOS_OK == eres)
		{
			const auto bindings = CDSLPlanTemplate::ConstructedBindings(prule, pmodel, pexprTarget, &origins);
			GPOS_UNITTEST_ASSERT(bindings.find("\"shared_inputs\":[[{\"symbol\":\"t1\",\"reads\":["
				"{\"template_path\":\"r/0\",\"plan_path\":\"r/0/0\"}]},{\"symbol\":\"t2\",\"reads\":["
				"{\"template_path\":\"r/1\",\"plan_path\":\"r/0/1\"}]}]]") != std::string::npos);
			// Shared consumers must expose their own remapped keys, never a
			// producer's column identity or the sibling consumer's columns.
			for (ULONG child = 0; child < 2; ++child)
			{
				CExpression *consumer = (*pexprUnion)[child];
				CKeyCollection *keys = consumer->DeriveKeyCollection();
				GPOS_UNITTEST_ASSERT(nullptr != keys && 0 < keys->Keys());
				CColRefSet *key = keys->PcrsKey(mp, 0);
				eres = consumer->DeriveOutputColumns()->ContainsAll(key) &&
					(*pexprUnion)[1 - child]->DeriveOutputColumns()->IsDisjoint(key)
					? GPOS_OK : GPOS_FAILED;
				key->Release();
				GPOS_UNITTEST_ASSERT(GPOS_OK == eres);
			}
			// A key retained inside the producer is not a consumer key when
			// its columns were not exported (for example EXISTS(Input)).
			CCTEInfo *ctes = COptCtxt::PoctxtFromTLS()->Pcteinfo();
			const ULONG id = ctes->next_id();
			CColRefArray *empty = GPOS_NEW(mp) CColRefArray(mp);
			(void) CXformUtils::PexprAddCTEProducer(mp, id, empty, pexprSource);
			CExpression *consumer = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalCTEConsumer(mp, id, empty));
			GPOS_UNITTEST_ASSERT(nullptr == consumer->DeriveKeyCollection());
			consumer->Release();
		}
		if (GPOS_OK == eres)
		{
			CExpression *pexprConsumer = (*pexprUnion)[0];
			CDSLModel *pmodelInline = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher matcherInline(mp, pruleInline);
			CDSLConstraintChecker checkerInline(mp);
			CExpression *pexprInlined = nullptr;
			CXformSet *pxfs = CLogicalCTEConsumer::PopConvert(
				pexprConsumer->Pop())->PxfsCandidates(mp);
			if (pxfs->Get(CXform::ExfDSLRuleCTEConsumer) &&
				matcherInline.FMatch(pruleInline->PfragSrc()->PopRoot(),
								 pexprConsumer, pmodelInline) &&
				checkerInline.FCheck(pruleInline, pmodelInline))
			{
				CDSLInstantiator instantiator(mp);
				pexprInlined =
					instantiator.PexprInstantiate(pruleInline, pmodelInline);
			}
			eres = nullptr != pexprInlined &&
			COperator::EopLogicalCTEConsumer != pexprInlined->Pop()->Eopid() &&
			pexprInlined->DeriveOutputColumns()->Equals(
				pexprConsumer->DeriveOutputColumns())
				? GPOS_OK
				: GPOS_FAILED;
			pxfs->Release();
			CRefCount::SafeRelease(pexprInlined);
			pmodelInline->Release();
		}
		GPOS_UNITTEST_ASSERT(GPOS_OK == eres);
		if (GPOS_OK == eres)
		{
			CDSLModel *pmodelAnchor = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher matcherAnchor(mp, pruleAnchor);
			CExpression *pexprUnwrapped = nullptr;
			if (matcherAnchor.FMatch(pruleAnchor->PfragSrc()->PopRoot(),
									pexprTarget, pmodelAnchor) &&
				checker.FCheck(pruleAnchor, pmodelAnchor))
			{
				CDSLInstantiator instantiator(mp);
				pexprUnwrapped =
					instantiator.PexprInstantiate(pruleAnchor, pmodelAnchor);
			}
			eres = nullptr != pexprUnwrapped &&
				COperator::EopLogicalSelect == pexprUnwrapped->Pop()->Eopid() &&
				2 == pexprUnwrapped->Arity() &&
				CUtils::FScalarConstTrue((*pexprUnwrapped)[1]) &&
				(*pexprUnwrapped)[0]->DeriveOutputColumns()->Equals(
					pexprUnion->DeriveOutputColumns())
				? GPOS_OK
				: GPOS_FAILED;
			CRefCount::SafeRelease(pexprUnwrapped);
			pmodelAnchor->Release();

			CEngine engine(mp);
			auto *root = CEngine::PgexprFirst(engine.PgroupInsert(
				nullptr, pexprTarget, CXform::ExfInvalid, nullptr, false));
			CDSLRulePrefixIndex index(mp);
			index.Insert(pruleAnchor, 0, COperator::EopLogicalCTEAnchor);
			CAutoRef<CExpressionArray> enabled(index.PdrgpexprBindings(mp, root));
			GPOS_UNITTEST_ASSERT(enabled->Size());
			COptCtxt::PoctxtFromTLS()->Pcteinfo()->DisableInlining();
			CAutoRef<CExpressionArray> disabled(index.PdrgpexprBindings(mp, root));
			GPOS_UNITTEST_ASSERT(!disabled->Size());
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	// A correlation parameter cannot escape into an unparameterized CTE.
	CExpression *predicate = fix.PexprPredAtom(fix.PcrCreateInt4("outer_parameter"));
	CExpression *correlated = fix.PexprLogicalSelect(pexprSource, predicate);
	predicate->Release();
	CDSLModel *correlatedModel = GPOS_NEW(mp) CDSLModel(mp);
	const BOOL matched = matcher.FMatch(prule->PfragSrc()->PopRoot(),
		correlated, correlatedModel) && checker.FCheck(prule, correlatedModel);
	if (!matched || correlated->DeriveOuterReferences()->Size() != 1)
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		CExpression *shared = instantiator.PexprInstantiate(prule, correlatedModel);
		if (nullptr != shared)
		{
			eres = GPOS_FAILED;
		}
		CRefCount::SafeRelease(shared);
	}
	correlatedModel->Release();
	correlated->Release();
	pexprSource->Release();
	CRefCount::SafeRelease(prule);
	CRefCount::SafeRelease(pruleInline);
	pruleAnchor->Release();
	return eres;
}

GPOS_RESULT
CDSLUnionTest::EresUnittest_SharedBranchesUseCTE()
{
	for (const CHAR *text : {
		GPOPT_DSL_SHARED_UNION_RULE,
		"Input<t0>|Union<a0 s0>(Input<t1>,Input<t2>)|"
		"t1 := t0;t2 := t0;OutputAttrs(a0,t0);"
		"SchemaFromAttrs(s0,a0);TableShared(t1,t2)",
		"Input<t0>|Union<a0 s0>(Input<t1>,Input<t2>)|"
		"t1 := t0;t2 := t1;OutputAttrs(a0,t0);"
		"SchemaFromAttrs(s0,a0);TableShared(t1,t2)",
		"Input<t0>|Union<a0 s0>(Input<t1>,Input<t2>)|"
		"TableEq(t1,t0);t2 := t1;OutputAttrs(a0,t0);"
		"SchemaFromAttrs(s0,a0);TableShared(t1,t2)"})
	{
		const auto result = EresSharedBranchesUseCTE(text);
		if (GPOS_OK != result)
			GPOS_TRACE_FORMAT("shared input round-trip failed: %s", text);
		GPOS_UNITTEST_ASSERT(GPOS_OK == result);
	}
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CAutoRef<CExpression> left(CUtils::PexprLogicalCTGDummy(mp));
	CAutoRef<CExpression> right(CUtils::PexprLogicalCTGDummy(mp));
	CAutoRef<CExpression> predicate(CUtils::PexprScalarConstBool(mp, true));
	CAutoRef<CExpression> source(fix.PexprLogicalInnerJoin(
		left.Value(), right.Value(), predicate.Value()));
	// The two consumers can be built, but the declared Union columns belong to the other input.
	CAutoRef<CDSLRule> missingMap(PdslruleParseLocal(mp,
		"InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Union<a2 s0>(Input<t2>,Input<t3>)|"
		"t2 := t0;t3 := t0;TableShared(t2,t3);OutputAttrs(a2,t1);SchemaFromAttrs(s0,a2)"));
	GPOS_UNITTEST_ASSERT(nullptr != missingMap.Value());
	CAutoRef<CDSLModel> bindings(GPOS_NEW(mp) CDSLModel(mp));
	GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, missingMap.Value()).FMatch(
		missingMap->PfragSrc()->PopRoot(), source.Value(), bindings.Value()));
	GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(missingMap.Value(), bindings.Value()));
	CCTEInfo *ctes = COptCtxt::PoctxtFromTLS()->Pcteinfo();
	const ULONG existing = ctes->next_id();
	CColRefArray *columns = CLogicalConstTableGet::PopConvert(left->Pop())->PdrgpcrOutput();
	CExpression *producer = CXformUtils::PexprAddCTEProducer(mp, existing, columns, left.Value());
	ctes->IncrementConsumers(existing);
	CAutoRef<CExpression> rejected(CDSLInstantiator(mp).PexprInstantiate(
		missingMap.Value(), bindings.Value()));
	GPOS_UNITTEST_ASSERT(nullptr == rejected.Value());
	CAutoRef<CExpressionArray> after(ctes->PdrgPexpr(mp));
	GPOS_UNITTEST_ASSERT(after->Size() == 1 && (*after.Value())[0] == producer);
	GPOS_UNITTEST_ASSERT(ctes->FUsed(existing) && ctes->UlConsumers(existing) == 1);
	const ULONG next = ctes->next_id();
	for (ULONG id = existing + 1; id < next; ++id)
	{
		GPOS_UNITTEST_ASSERT(ctes->UlConsumers(id) == 0);
	}
	// This target builds successfully, but the CBO output guard requires the right columns too.
	CAutoRef<CDSLRule> dropsRight(PdslruleParseLocal(mp,
		"InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Union<a2 s0>(Input<t2>,Input<t3>)|"
		"t2 := t0;t3 := t0;TableShared(t2,t3);OutputAttrs(a2,t0);SchemaFromAttrs(s0,a2)"));
	CDSLRuleEngine *engine = CDSLRuleEngine::Instance();
	CDSLRewriteDecision *built = engine->PdecisionEvaluate(mp, dropsRight.Value(), source.Value());
	GPOS_UNITTEST_ASSERT(EdsldecisionReady == built->Status());
	GPOS_DELETE(built);
	CAutoRef<CExpression> dropped(engine->PexprApply(mp, dropsRight.Value(), source.Value()));
	GPOS_UNITTEST_ASSERT(nullptr == dropped.Value());
	CAutoRef<CExpressionArray> remaining(ctes->PdrgPexpr(mp));
	GPOS_UNITTEST_ASSERT(remaining->Size() == 1 && (*remaining.Value())[0] == producer);

	// Overlapping declarations and transitive aliases share a single producer slot.
	CAutoRef<CDSLRule> chain(PdslruleParseLocal(mp,
		"Input<t0>|Union<a0 s0>(Input<t1>,Union<a1 s1>(Input<t2>,Input<t3>))|"
		"t1 := t0;t2 := t1;t3 := t2;TableShared(t1,t2);TableShared(t2,t3);"
		"OutputAttrs(a0,t0);SchemaFromAttrs(s0,a0);OutputAttrs(a1,t0);SchemaFromAttrs(s1,a1)"));
	GPOS_UNITTEST_ASSERT(chain.Value() && !chain->PconInvalidSharedInput() &&
		chain->SharedSources().size() == 1);
	auto *target = chain->PfragTgt()->PopRoot();
	for (const auto *input : {(*target)[0], (*(*target)[1])[0], (*(*target)[1])[1]})
		GPOS_UNITTEST_ASSERT(chain->UlSharedSlot((*input->Pdrgpsym())[0]) == 0);

	CAutoRef<CDSLRule> sharing(PdslruleParseLocal(mp,
		"Input<t0>|Union<a0 s0>(Input<t1>,Input<t2>)|"
		"t1 := t0;t2 := t0;OutputAttrs(a0,t0);SchemaFromAttrs(s0,a0);TableShared(t1,t2)"));
	for (BOOL publish : {false, true})
	{
		CDSLRewriteDecision *decision = engine->PdecisionEvaluate(mp, sharing.Value(), left.Value());
		GPOS_UNITTEST_ASSERT(EdsldecisionReady == decision->Status());
		const ULONG id = CLogicalCTEAnchor::PopConvert(decision->PexprTarget()->Pop())->Id();
		GPOS_UNITTEST_ASSERT(2 == ctes->UlConsumers(id));
		CAutoRef<CExpression> accepted(publish ? decision->PexprDetachTarget() : nullptr);
		GPOS_DELETE(decision);
		CAutoRef<CExpressionArray> producers(ctes->PdrgPexpr(mp));
		GPOS_UNITTEST_ASSERT(producers->Size() == (publish ? 2U : 1U));
		GPOS_UNITTEST_ASSERT(ctes->UlConsumers(id) == (publish ? 2U : 0U));
		GPOS_UNITTEST_ASSERT(ctes->UlConsumers(existing) == 1);
	}
	for (const CHAR *shared : {"TableShared(t2,t3)",
		"TableShared(t0,t2)", "TableShared(t2,t2)"})
	{
		const std::string text = std::string(
			"InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"
			"InnerJoin<p1 a2 a3>(Input<t2>,Input<t3>)|"
			"t2 := t0;t3 := t1;p1 := p0;a2 := a0;a3 := a1;") + shared;
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(
			rule->PfragSrc()->PopRoot(), source.Value(), model.Value()));
		// Different captures, source-side names, and self-sharing remain invalid.
		const CDSLConstraint *failed = nullptr;
		GPOS_UNITTEST_ASSERT(!CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value(), &failed));
		GPOS_UNITTEST_ASSERT(failed && failed == rule->PconInvalidSharedInput());
		GPOS_UNITTEST_ASSERT(!CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
	}
	return GPOS_OK;
}
