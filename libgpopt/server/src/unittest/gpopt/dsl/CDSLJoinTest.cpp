//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLJoinTest.cpp
//
//	@doc:
//		Implementation of the Join three-stage tests (see header). Builds a live
//		CLogicalInnerJoin via the fixture, drives match -> instantiate, and asserts
//		join-key binding / predicate preservation / operator-identity gating and
//		the (FK-less) Reference rejection.
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLJoinTest.h"

#include <cstring>
#include <string>

#include "gpopt/base/CQueryContext.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/engine/CEngine.h"
#include "gpopt/xforms/CXformFactory.h"
#include "gpos/task/CAutoTraceFlag.h"

#include "gpos/base.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/common/CAutoP.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/operators/CPatternNode.h"
#include "gpopt/xforms/CXformImplementApply.h"
#include "gpopt/xforms/CXformImplementMaxOneRow.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CPhysicalAssert.h"
#include "gpos/io/COstreamString.h"
#include "naucrates/dxl/CDXLUtils.h"
#include "naucrates/dxl/operators/CDXLPhysicalAssert.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/operators/CLogicalCTEConsumer.h"
#include "gpopt/operators/CLogicalFullOuterJoin.h"
#include "gpopt/operators/CLogicalInnerApply.h"
#include "gpopt/operators/CLogicalInnerJoin.h"
#include "gpopt/operators/CLogicalLeftOuterApply.h"
#include "gpopt/operators/CLogicalLeftOuterJoin.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApplyNotIn.h"
#include "gpopt/operators/CLogicalLeftAntiSemiCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiCorrelatedApplyNotIn.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoin.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoinNotIn.h"
#include "gpopt/operators/CLogicalLeftSemiApply.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalLeftSemiCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

// identity InnerJoin rule: target reuses source's tables / join-key attrs.
#define GPOPT_DSL_JOIN_IDENTITY_RULE                              \
	"InnerJoin<a0 a1>(Input<t0>,Input<t1>)|"                      \
	"InnerJoin<a2 a3>(Input<t4>,Input<t5>)|"                      \
	"TableEq(t4,t0);TableEq(t5,t1);AttrsEq(a2,a0);AttrsEq(a3,a1)"

// a Reference-guarded InnerJoin rule: fires only if t0.a0 -> t1.a1 is an FK.
#define GPOPT_DSL_JOIN_REFERENCE_RULE                             \
	"InnerJoin<a0 a1>(Input<t0>,Input<t1>)|"                      \
	"InnerJoin<a2 a3>(Input<t4>,Input<t5>)|"                      \
	"TableEq(t4,t0);TableEq(t5,t1);AttrsEq(a2,a0);AttrsEq(a3,a1);" \
	"Reference(t0,a0,t1,a1)"

#define GPOPT_DSL_NESTED_JOIN_IDENTITY_RULE                              \
	"InnerJoin<a0 a1>(InnerJoin<a2 a3>(Input<t0>,Input<t1>),Input<t2>)|" \
	"InnerJoin<a4 a5>(InnerJoin<a6 a7>(Input<t3>,Input<t4>),Input<t5>)|" \
	"TableEq(t3,t0);TableEq(t4,t1);TableEq(t5,t2);"                       \
	"AttrsEq(a4,a0);AttrsEq(a5,a1);AttrsEq(a6,a2);AttrsEq(a7,a3)"

#define GPOPT_DSL_JOIN_OUTPUT_COMMUTE_RULE                               \
	"InnerJoin<a0 a1 a2 s0>(Input<t0>,Input<t1>)|"                       \
	"InnerJoin<a3 a4 a5 s1>(Input<t2>,Input<t3>)|"                       \
	"TableEq(t2,t1);TableEq(t3,t0);AttrsEq(a3,a1);AttrsEq(a4,a0);"       \
	"AttrsEq(a5,a2);SchemaEq(s1,s0)"

#define GPOPT_DSL_JOIN_RESIDUAL_IDENTITY_RULE                            \
	"InnerJoin<a0 a1 p0 a2 a3>(Input<t0>,Input<t1>)|"                    \
	"InnerJoin<a4 a5 p1 a6 a7>(Input<t2>,Input<t3>)|"                    \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a2,t0);AttrsSub(a3,t1);"   \
	"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a4,a0);AttrsEq(a5,a1);"       \
	"PredicateEq(p1,p0);AttrsEq(a6,a2);AttrsEq(a7,a3)"

#define GPOPT_DSL_JOIN_PREDICATE_IDENTITY_RULE                         \
	"InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"                        \
		"InnerJoin<p1 a2 a3>(Input<t2>,Input<t3>)|"                        \
		"AttrsSub(a0,t0);AttrsSub(a1,t1);TableEq(t2,t0);TableEq(t3,t1);"  \
		"PredicateEq(p1,p0);AttrsEq(a2,a0);AttrsEmpty(a1);AttrsEmpty(a3)"

#define GPOPT_DSL_FULL_JOIN_IDENTITY_RULE                              \
	"FullJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"                         \
	"FullJoin<p1 a2 a3>(Input<t2>,Input<t3>)|"                         \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);"                \
	"AttrsEq(a2,a0);AttrsEq(a3,a1)"

#define GPOPT_DSL_FULL_JOIN_EXPANSION_RULE                             \
	"FullJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"                         \
	"Union<a2 s0 a3 a4>("                                              \
	"LeftJoin<p1 a5 a6>(Input<t2>,Input<t3>),"                         \
	"Compute<e0 a7 s1>(AntiJoin<p2 a8 a9>(Input<t4>,Input<t5>)))|"     \
	"TableEq(t2,t0);TableEq(t5,t0);TableShared(t2,t5);"                \
	"TableEq(t3,t1);TableEq(t4,t1);TableShared(t3,t4);"                \
	"PredicateEq(p1,p0);PredicateEq(p2,p0);"                           \
	"AttrsEq(a5,a0);AttrsEq(a6,a1);AttrsEq(a8,a1);AttrsEq(a9,a0);"    \
	"OutputAttrs(a10,t0);OutputAttrs(a11,t1);"                         \
	"AttrsUnion(a2,a10,a11);SchemaFromAttrs(s0,a2);AttrsEq(a3,a2);"   \
	"ExprNulls(e0,a10,a12);AttrsUnion(a4,a12,a11);"                   \
	"AttrsEmpty(a7);SchemaFromAttrs(s1,a12);Deterministic(p0)"

#define GPOPT_DSL_LEFT_JOIN_EXPANSION_RULE                             \
	"LeftJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"                         \
	"Union<a2 s0 a3 a4>("                                              \
	"InnerJoin<p1 a5 a6>(Input<t2>,Input<t3>),"                        \
	"Compute<e0 a7 s1>(AntiJoin<p2 a8 a9>(Input<t4>,Input<t5>)))|"     \
	"TableEq(t2,t0);TableEq(t4,t0);TableShared(t2,t4);"                \
	"TableEq(t3,t1);TableEq(t5,t1);TableShared(t3,t5);"                \
	"PredicateEq(p1,p0);PredicateEq(p2,p0);"                           \
	"AttrsEq(a5,a0);AttrsEq(a6,a1);AttrsEq(a8,a0);AttrsEq(a9,a1);"    \
	"OutputAttrs(a10,t0);OutputAttrs(a11,t1);"                         \
	"AttrsUnion(a2,a10,a11);SchemaFromAttrs(s0,a2);AttrsEq(a3,a2);"   \
	"ExprNulls(e0,a11,a12);AttrsUnion(a4,a10,a12);"                   \
	"AttrsEmpty(a7);SchemaFromAttrs(s1,a12);Deterministic(p0)"

#define GPOPT_DSL_FALSE_LEFT_JOIN_EMPTY_RULE                           \
	"LeftJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"                         \
	"LeftJoin<p1 a2 a3>(Input<t2>,Empty<t3>)|"                         \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);PredicateFalse(p0);"              \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);"                \
	"AttrsEq(a2,a0);AttrsEq(a3,a1);ErrorFree(t1)"

#define GPOPT_DSL_SEMI_JOIN_IDENTITY_RULE                             \
	"SemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"                        \
	"SemiJoin<p1 a2 a3>(Input<t2>,Input<t3>)|"                        \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);"               \
	"AttrsEq(a2,a0);AttrsEq(a3,a1)"

#define GPOPT_DSL_UNCORRELATED_SEMI_APPLY_RULE                        \
	"SemiApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"                    \
	"SemiJoin<p1 a3 a4>(Input<t2>,Input<t3>)|"                        \
	"t2 := t0;t3 := t1;p1 := p0;"                                  \
	"a3 := a0;a4 := a1;AttrsEmpty(a2);"                             \
	"ErrorFree(p0);ErrorFree(p1)"

#define GPOPT_DSL_UNCORRELATED_ANTI_APPLY_RULE                        \
	"AntiApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"                    \
	"AntiJoin<p1 a3 a4>(Input<t2>,Input<t3>)|"                        \
	"t2 := t0;t3 := t1;p1 := p0;"                                  \
	"a3 := a0;a4 := a1;AttrsEmpty(a2);"                             \
	"ErrorFree(p0);ErrorFree(p1)"

#define GPOPT_DSL_UNCORRELATED_NOT_IN_APPLY_RULE                     \
	"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"              \
	"AntiJoinNotIn<p1 a3 a4>(Input<t2>,Input<t3>)|"                  \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);"               \
	"AttrsEq(a3,a0);AttrsEq(a4,a1);AttrsEmpty(a2);"                   \
	"AttrsSub(a0,t0);AttrsSub(a1,t1)"

#define GPOPT_DSL_INDEPENDENT_NOT_IN_EXPANSION_RULE                  \
	"AntiJoinNotIn<p0 a0 a1>(Input<t0>,Input<t1>)|"                  \
	"Union<a2 s0 a3 a4>(Exists(Filter<p1 a5>(Input<t2>),Input<t3>)," \
	"NotExists(Input<t4>,Input<t5>))|"                                \
	"TableEq(t2,t0);TableEq(t4,t0);TableShared(t2,t4);"              \
	"TableEq(t3,t1);TableEq(t5,t1);TableShared(t3,t5);"              \
	"PredicateEq(p1,p0);AttrsEq(a5,a0);AttrsSub(a0,t0);AttrsEmpty(a1);" \
	"OutputAttrs(a2,t0);SchemaFromAttrs(s0,a2);AttrsEq(a3,a2);"       \
	"AttrsEq(a4,a2);Deterministic(p0);ErrorFree(p0);ErrorFree(t1);ErrorFree(t0)"

#define GPOPT_DSL_CORRELATED_NOT_IN_FILTER_RULE                           \
	"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|" \
	"AntiJoinNotIn<p2 a5 a6 p3 a7 a8>(Input<t2>,Input<t3>)|"              \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p2,p0);"                    \
	"AttrsEq(a5,a0);AttrsEq(a6,a1);PredicateEq(p3,p1);"                    \
	"AttrsEq(a7,a4);AttrsEq(a8,a3);AttrsEq(a2,a4);"                        \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a3,t1);AttrsSub(a4,t0)"

#define GPOPT_DSL_QUALIFIED_NOT_IN_IDENTITY_RULE                         \
	"AntiJoinNotIn<p0 a0 a1 p1 a2 a3>(Input<t0>,Input<t1>)|"             \
	"AntiJoinNotIn<p2 a4 a5 p3 a6 a7>(Input<t2>,Input<t3>)|"             \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p2,p0);"                   \
	"AttrsEq(a4,a0);AttrsEq(a5,a1);PredicateEq(p3,p1);"                  \
	"AttrsEq(a6,a2);AttrsEq(a7,a3)"

#define GPOPT_DSL_UNCORRELATED_INNER_APPLY_RULE                       \
	"InnerApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"                   \
	"InnerJoin<p1 a3 a4>(Input<t2>,Input<t3>)|"                       \
	"t2 := t0;t3 := t1;p1 := p0;"                                  \
	"a3 := a0;a4 := a1;AttrsEmpty(a2)"

#define GPOPT_DSL_UNCORRELATED_LEFT_OUTER_APPLY_RULE                  \
	"LeftApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"                    \
	"LeftJoin<p1 a3 a4>(Input<t2>,Input<t3>)|"                        \
	"t2 := t0;t3 := t1;p1 := p0;"                                  \
	"a3 := a0;a4 := a1;AttrsEmpty(a2)"

#define GPOPT_DSL_BUILD_UNCORRELATED_SEMI_APPLY_RULE                  \
	"SemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"                        \
	"SemiApply<p1 a2 a3 a4>(Input<t2>,Input<t3>)|"                    \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);"               \
	"AttrsEq(a2,a0);AttrsEq(a3,a1);AttrsEmpty(a4);"                   \
	"ErrorFree(p0);ErrorFree(p1)"

#define GPOPT_DSL_SEMI_APPLY_FILTER_TO_JOIN_RULE                         \
	"SemiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"    \
	"SemiJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"                           \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateAnd(p2,p0,p1);"              \
	"AttrsEq(a2,a4);AttrsUnion(a5,a0,a4);AttrsUnion(a6,a1,a3);"          \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a3,t1);AttrsSub(a4,t0);"   \
	"Deterministic(p0);Deterministic(p1);Deterministic(p2);"             \
	"ErrorFree(p0);ErrorFree(p1);ErrorFree(p2)"

#define GPOPT_DSL_ANTI_APPLY_FILTER_TO_JOIN_RULE                         \
	"AntiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"    \
	"AntiJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"                           \
	"TableEq(t2,t0);TableEq(t3,t1);PredicateAnd(p2,p0,p1);"              \
	"AttrsEq(a2,a4);AttrsUnion(a5,a0,a4);AttrsUnion(a6,a1,a3);"          \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a3,t1);AttrsSub(a4,t0);"   \
	"Deterministic(p0);Deterministic(p1);Deterministic(p2);"             \
	"ErrorFree(p0);ErrorFree(p1);ErrorFree(p2)"

static CDSLRule *
PdslruleParseLocal(CMemoryPool *mp, const CHAR *sz_dsl)
{
	CWStringDynamic strErr(mp);
	CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, sz_dsl, "EQ" /*verdict*/, &strErr);
	if (nullptr == rule) GPOS_TRACE_FORMAT("Join rule parse failed: %ls", strErr.GetBuffer());
	return rule;
}

// build InnerJoin(Get t0[2], Get t1[2], t0.c0 = t1.c0). Returns the two Gets and
// the join; caller owns them.
static void
BuildInnerJoinEqui(CDSLTestFixture &fix, CExpression **ppLeft,
				   CExpression **ppRight, CExpression **ppJoin)
{
	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("t0", 2, &pdrgpcrLeft);
	CExpression *pexprRight = fix.PexprLogicalGet("t1", 2, &pdrgpcrRight);

	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);
	pexprPred->Release();

	*ppLeft = pexprLeft;
	*ppRight = pexprRight;
	*ppJoin = pexprJoin;
}

// Fresh row Apply uses a scalar SubPlan only for an eligible bounded scalar RHS.
static GPOS_RESULT
EresExplicitIndependentRowApply()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	// Unbounded, bounded, zero-column, and bounded but externally
	// correlated RHS; then one-column correlated inputs, bounded/unbounded,
	// and a bounded input with a nontrivial ON.
	for (BOOL complete : {false, true})
		for (BOOL outer : {false, true})
			for (ULONG shape = 0; shape < 7; shape++)
			{
				if (complete && 6 == shape)
					continue;  // ON belongs only to the predicate-bearing form.
				CDSLTestFixture fix(mp);
				const BOOL emptySchema = 2 == shape;
				const std::string kind = outer ? "Left" : "Inner";
				const std::string text =
					kind + "Join<p0 a0 a1>(Input<t0>,Input<t1>)|" + kind +
					(complete ? "Apply(Input<t2>,Input<t3>)|t2 := t0;t3 := t1"
							  : "Apply<p1 a2 a3 a4>(Input<t2>,Input<t3>)|"
								"t2 := t0;t3 := t1;p1 := p0;a2 := a0;a3 := "
								"a1;AttrsEmpty(a4)");
				CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text.c_str()));
				GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
				CExpression *left = fix.PexprLogicalGet("fresh_apply_left", 1);
				CColRefArray *rightCols = nullptr;
				CExpression *right =
					emptySchema ? GPOS_NEW(mp) CExpression(
									  mp, GPOS_NEW(mp) CLogicalConstTableGet(
											  mp, GPOS_NEW(mp) CColRefArray(mp),
											  GPOS_NEW(mp) IDatum2dArray(mp)))
								: fix.PexprLogicalGet("fresh_apply_right", 4 <= shape ? 1 : 2,
													  &rightCols);
				if (3 <= shape)
				{
					CColRefArray *externalCols = nullptr;
					CAutoRef<CExpression> external(
						fix.PexprLogicalGet("external", 1, &externalCols));
					if (5 == shape)
					{
						// Two known rows avoid requiring relation constraint metadata.
						right->Release();
						IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
						rows->Append(GPOS_NEW(mp) IDatumArray(mp));
						rows->Append(GPOS_NEW(mp) IDatumArray(mp));
						right = CUtils::PexprAddProjection(mp,
							GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(
								mp, GPOS_NEW(mp) CColRefArray(mp), rows)),
							CUtils::PexprScalarIdent(mp, (*externalCols)[0]));
					}
					else
					{
						CAutoRef<CExpression> predicate(
							fix.PexprEqPred((*rightCols)[0], (*externalCols)[0]));
						CExpression *selected = fix.PexprLogicalSelect(right, predicate.Value());
						right->Release();
						right = selected;
					}
				}
				if (1 == shape || 3 == shape || 4 == shape || 6 == shape)
					right = GPOS_NEW(mp) CExpression(
						mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), right);
				COperator *join =
					outer ? static_cast<COperator *>(
								GPOS_NEW(mp) CLogicalLeftOuterJoin(mp))
						  : static_cast<COperator *>(GPOS_NEW(mp)
														 CLogicalInnerJoin(mp));
				CAutoRef<CExpression> source(GPOS_NEW(mp) CExpression(
					mp, join, left, right,
					CUtils::PexprScalarConstBool(mp, 6 != shape)));
				CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
				GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value())
										 .FMatch(rule->PfragSrc()->PopRoot(),
												 source.Value(),
												 model.Value()));
				GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(
					rule.Value(), model.Value()));
				CAutoRef<CExpression> target(
					CDSLInstantiator(mp).PexprInstantiate(rule.Value(),
														  model.Value()));
				GPOS_UNITTEST_ASSERT(
					(nullptr != target.Value()) ==
					((shape < 3 && !emptySchema && (!outer || 1 == shape)) ||
					 (4 == shape && outer)));
				if (nullptr == target.Value())
					continue;
				const auto *apply = CLogicalApply::PopConvert(target->Pop());
				GPOS_UNITTEST_ASSERT(
					!apply->FPattern() && apply->FCorrelated() == (4 == shape) &&
					apply->EopidOriginSubq() == (4 == shape
						? COperator::EopScalarSubquery : COperator::EopSentinel) &&
					apply->PdrgPcrInner()->Size() == (4 == shape ? 1 : 2) &&
					apply->Eopid() == (4 == shape
						? COperator::EopLogicalLeftOuterCorrelatedApply : outer
										   ? COperator::EopLogicalLeftOuterApply
										   : COperator::EopLogicalInnerApply));
				GPOS_UNITTEST_ASSERT((*target)[0] == left &&
									 (*target)[1] == right &&
									 (*target)[2]->Matches((*source)[2]) &&
									 target->DeriveOutputColumns()->Equals(
										 source->DeriveOutputColumns()));
				if (complete)
				{
					const std::string roundtrip =
						kind + "Apply(Input<t0>,Input<t1>)|" + kind +
						"Apply(Input<t2>,Input<t3>)|t2 := t0;t3 := t1";
					CAutoRef<CDSLRule> same(
						PdslruleParseLocal(mp, roundtrip.c_str()));
					GPOS_UNITTEST_ASSERT(nullptr != same.Value());
					CAutoRef<CDSLModel> bindings(GPOS_NEW(mp) CDSLModel(mp));
					GPOS_UNITTEST_ASSERT(
						CDSLMatcher(mp, same.Value())
							.FMatch(same->PfragSrc()->PopRoot(), target.Value(),
									bindings.Value()));
					CAutoRef<CExpression> rebuilt(
						CDSLInstantiator(mp).PexprInstantiate(
							same.Value(), bindings.Value()));
					GPOS_UNITTEST_ASSERT(nullptr != rebuilt.Value() &&
										 rebuilt->Matches(target.Value()));
					for (BOOL origin : {false, true})
					{
						CColRefArray *inner = apply->PdrgPcrInner();
						inner->AddRef();
						left->AddRef();
						right->AddRef();
						const auto metadata = origin
												  ? COperator::EopScalarSubquery
												  : COperator::EopSentinel;
						COperator *bad =
							outer ? static_cast<COperator *>(
										GPOS_NEW(mp) CLogicalLeftOuterApply(
											mp, inner, metadata))
								  : static_cast<COperator *>(
										GPOS_NEW(mp) CLogicalInnerApply(
											mp, inner, metadata));
						CAutoRef<CExpression> incompatible(
							GPOS_NEW(mp) CExpression(
								mp, bad, left, right,
								CUtils::PexprScalarConstBool(mp, origin)));
						CAutoRef<CDSLModel> rejected(GPOS_NEW(mp)
														 CDSLModel(mp));
						GPOS_UNITTEST_ASSERT(
							!CDSLMatcher(mp, same.Value())
								 .FMatch(same->PfragSrc()->PopRoot(),
										 incompatible.Value(),
										 rejected.Value()));
					}
				}
			}
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresExplicitIndependentRowApply),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_PhysicalApply),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_PhysicalMaxOneRow),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_MatchBindsJoinKeys),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_InstantiatePreservesJoin),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_FullJoinRoundTrip),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_FullJoinExpansion),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_LeftJoinExpansion),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_ExtendedOutputPreservesCommutedJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_NestedJoinPredicatesStayLocal),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_NonEquiPredicateResidual),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_PredicateOnlyJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_ExplicitSemiJoinBindsCompletePredicate),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_UncorrelatedSemiApplyBuildsSemiJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_UncorrelatedAntiApplyBuildsAntiJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_UncorrelatedNotInApplyBuildsNotInJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_IndependentNotInRoutesAndMatches),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::
				EresUnittest_CorrelatedNotInFilterBuildsQualifiedJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_UncorrelatedInnerApplyBuildsInnerJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::
				EresUnittest_UncorrelatedLeftOuterApplyBuildsLeftJoin),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_ExistentialApplyCorrelations),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_PredicateAndBuildsSemiJoinCondition),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_PredicateAndBuildsAntiJoinCondition),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_FalseLeftJoinBuildsEmptyInput),
		GPOS_UNITTEST_FUNC(CDSLJoinTest::EresUnittest_NoFireOnWrongRoot),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_ReferenceRejectsWithoutFK),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_ReferenceAcceptsReflexiveBaseColumn),
		GPOS_UNITTEST_FUNC(
			CDSLJoinTest::EresUnittest_ReferenceRejectsFilteredReflexiveTarget),
	};

	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_PhysicalMaxOneRow()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CAutoRef<CXformImplementMaxOneRow> xform(GPOS_NEW(mp)
												 CXformImplementMaxOneRow(mp));
	CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
	CAutoRef<CXformResult> result(GPOS_NEW(mp) CXformResult(mp));
	CAutoRef<CExpression> expr(
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp),
								 fix.PexprLogicalGet("max_one_row", 2)));
	CExpressionHandle handle(mp);
	handle.Attach(expr.Value());
	GPOS_UNITTEST_ASSERT(xform->Exfp(handle) ==
						 CXform::ExfpNone); // GPDB fixture
	xform->Transform(context.Value(), result.Value(), expr.Value());
	GPOS_UNITTEST_ASSERT(result->Size() == 1);
	auto *physical = (*result->Pdrgpexpr())[0];
	GPOS_UNITTEST_ASSERT(physical->Arity() == 1 &&
						 (*physical)[0] == (*expr)[0]);
	auto *op = CPhysicalAssert::PopConvert(physical->Pop());
	GPOS_UNITTEST_ASSERT(op->FMaxOneRow() && !op->FPassThruStats());
	CAutoRef<CPhysicalAssert> ordinary(GPOS_NEW(mp) CPhysicalAssert(
		mp, GPOS_NEW(mp)
				CException(CException::ExmaSQL, CException::ExmiSQLMaxOneRow)));
	GPOS_UNITTEST_ASSERT(!op->Matches(ordinary.Value()) &&
						 ordinary->FPassThruStats());

	// The optional attribute defaults to false for existing DXL assets.
	const CHAR *xml =
		"<dxl:DXLMessage xmlns:dxl=\"http://greenplum.com/dxl/2010/12/\">"
		"<dxl:Plan Id=\"0\" SpaceSize=\"0\"><dxl:Assert ErrorCode=\"21000\">"
		"<dxl:Properties><dxl:Cost StartupCost=\"0\" TotalCost=\"1\" "
		"Rows=\"1\" Width=\"0\"/></dxl:Properties>"
		"<dxl:ProjList/><dxl:AssertConstraintList><dxl:AssertConstraint "
		"ErrorMessage=\"cardinality\">"
		"<dxl:ConstValue TypeMdid=\"0.16.1.0\" IsNull=\"false\" "
		"Value=\"true\"/>"
		"</dxl:AssertConstraint></dxl:AssertConstraintList>"
		"<dxl:Result><dxl:Properties><dxl:Cost StartupCost=\"0\" "
		"TotalCost=\"1\" Rows=\"1\" Width=\"0\"/></dxl:Properties>"
		"<dxl:ProjList/><dxl:Filter/><dxl:OneTimeFilter/></dxl:Result>"
		"</dxl:Assert></dxl:Plan></dxl:DXLMessage>";
	ULLONG id, size;
	CAutoRef<gpdxl::CDXLNode> parsed(
		gpdxl::CDXLUtils::GetPlanDXLNode(mp, xml, nullptr, &id, &size));
	GPOS_UNITTEST_ASSERT(
		!gpdxl::CDXLPhysicalAssert::Cast(parsed->GetOperator())->FMaxOneRow());
	for (BOOL bounded : {false, true})
	{
		CAutoRef<gpdxl::CDXLNode> node(GPOS_NEW(mp) gpdxl::CDXLNode(
			mp, GPOS_NEW(mp) gpdxl::CDXLPhysicalAssert(mp, "21000", bounded)));
		parsed->GetProperties()->AddRef();
		node->SetProperties(parsed->GetProperties());
		for (ULONG i = 0; i < parsed->Arity(); ++i)
		{
			(*parsed)[i]->AddRef();
			node->AddChild((*parsed)[i]);
		}
		CWStringDynamic text(mp);
		COstreamString stream(&text);
		gpdxl::CDXLUtils::SerializePlan(mp, stream, node.Value(), 0, 0, true,
										false);
		CHAR *serialized =
			gpdxl::CDXLUtils::CreateMultiByteCharStringFromWCString(
				mp, text.GetBuffer());
		CAutoRef<gpdxl::CDXLNode> roundtrip(gpdxl::CDXLUtils::GetPlanDXLNode(
			mp, serialized, nullptr, &id, &size));
		GPOS_DELETE_ARRAY(serialized);
		GPOS_UNITTEST_ASSERT(
			gpdxl::CDXLPhysicalAssert::Cast(roundtrip->GetOperator())
				->FMaxOneRow() == bounded);
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_PhysicalApply()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CAutoRef<CXformImplementApply> xform(GPOS_NEW(mp) CXformImplementApply(mp));
	CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
	CAutoRef<CPatternNode> pattern(
		GPOS_NEW(mp) CPatternNode(mp, CPatternNode::EmtMatchRegularApply));
	for (auto kind :
		 {COperator::EopLogicalInnerApply, COperator::EopLogicalLeftOuterApply,
		  COperator::EopLogicalLeftSemiApply,
		  COperator::EopLogicalLeftSemiApplyIn,
		  COperator::EopLogicalLeftAntiSemiApply,
		  COperator::EopLogicalLeftAntiSemiApplyNotIn})
	{
		CColRefArray *left_cols, *right_cols;
		auto *left = fix.PexprLogicalGet("apply_left", 2, &left_cols);
		auto *right = fix.PexprLogicalGet("apply_right", 2, &right_cols);
		auto *columns = GPOS_NEW(mp) CColRefArray(mp);
		columns->Append((*right_cols)[0]);
		auto *predicate = fix.PexprEqPred((*left_cols)[1], (*right_cols)[1]);
		// A non-leaf inner input has a separate outer reference: both this
		// correlation and the Apply-local predicate must survive unchanged.
		right = CUtils::PexprLogicalSelect(
			mp, right, fix.PexprEqPred((*left_cols)[0], (*right_cols)[0]));
		COperator *logical = nullptr;
		COperator::EOperatorId expected = COperator::EopSentinel;
		switch (kind)
		{
		case COperator::EopLogicalInnerApply:
			logical = GPOS_NEW(mp)
				CLogicalInnerApply(mp, columns, COperator::EopScalarSubquery);
			expected = COperator::EopPhysicalInnerNLJoin;
			break;
		case COperator::EopLogicalLeftOuterApply:
			logical = GPOS_NEW(mp) CLogicalLeftOuterApply(
				mp, columns, COperator::EopScalarSubquery);
			expected = COperator::EopPhysicalLeftOuterNLJoin;
			break;
		case COperator::EopLogicalLeftSemiApply:
			logical = GPOS_NEW(mp) CLogicalLeftSemiApply(
				mp, columns, COperator::EopScalarSubqueryExists);
			expected = COperator::EopPhysicalLeftSemiNLJoin;
			break;
		case COperator::EopLogicalLeftSemiApplyIn:
			logical = GPOS_NEW(mp) CLogicalLeftSemiApplyIn(
				mp, columns, COperator::EopScalarSubqueryAny);
			expected = COperator::EopPhysicalLeftSemiNLJoin;
			break;
		case COperator::EopLogicalLeftAntiSemiApply:
			logical = GPOS_NEW(mp) CLogicalLeftAntiSemiApply(
				mp, columns, COperator::EopScalarSubqueryNotExists);
			expected = COperator::EopPhysicalLeftAntiSemiNLJoin;
			break;
		case COperator::EopLogicalLeftAntiSemiApplyNotIn:
			logical = GPOS_NEW(mp) CLogicalLeftAntiSemiApplyNotIn(
				mp, columns, COperator::EopScalarSubqueryAll);
			expected = COperator::EopPhysicalLeftAntiSemiNLJoinNotIn;
			break;
		default:
			GPOS_UNITTEST_ASSERT(false);
		}
		GPOS_UNITTEST_ASSERT(pattern->MatchesOperator(kind));
		CAutoRef<CExpression> expr(
			GPOS_NEW(mp) CExpression(mp, logical, left, right, predicate));
		// This fixture uses the GPDB cost model: the new implementation must
		// leave its existing correlated/distributed execution path unchanged.
		CExpressionHandle handle(mp);
		handle.Attach(expr.Value());
		GPOS_UNITTEST_ASSERT(xform->Exfp(handle) == CXform::ExfpNone);
		CAutoRef<CXformResult> result(GPOS_NEW(mp) CXformResult(mp));
		xform->Transform(context.Value(), result.Value(), expr.Value());
		GPOS_UNITTEST_ASSERT(result->Size() == 1);
		auto *physical = (*result->Pdrgpexpr())[0];
		GPOS_UNITTEST_ASSERT(physical->Pop()->Eopid() == expected &&
							 physical->Arity() == 3);
		for (ULONG i = 0; i < 3; ++i)
			GPOS_UNITTEST_ASSERT((*physical)[i] == (*expr)[i]);
	}
	GPOS_UNITTEST_ASSERT(
		!pattern->MatchesOperator(COperator::EopLogicalInnerCorrelatedApply));
	GPOS_UNITTEST_ASSERT(!pattern->MatchesOperator(
		COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn));
	GPOS_UNITTEST_ASSERT(
		!pattern->MatchesOperator(COperator::EopLogicalInnerJoin));
	return GPOS_OK;
}

static GPOS_RESULT
EresTestPredicateAndBuildsSemiJoinCondition(const CHAR *rule, ULONG scope = 0,
										 BOOL true_predicate = false)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, rule);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("predicate_and_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("predicate_and_inner", 2, &pdrgpcrInner);
	CColRefArray *enclosingColumns = nullptr;
	CAutoRef<CExpression> enclosing(
		fix.PexprLogicalGet("predicate_and_enclosing", 1, &enclosingColumns));
	const BOOL residual = 1 == scope || 3 == scope;
	if (0 != scope)
	{
		// The removed Filter and the retained input both read the SAME outer
		// column. Equality of their dependency sets does not prove decorrelation.
		// Also check the reverse dependency and a valid enclosing-scope read.
		CExpression *&child = 3 == scope ? pexprOuter : pexprInner;
		CColRef *column = 2 == scope ? (*enclosingColumns)[0] :
			(3 == scope ? (*pdrgpcrInner)[0] : (*pdrgpcrOuter)[0]);
		CExpression *predicate = fix.PexprPredAtom(column);
		CExpression *filtered = fix.PexprLogicalSelect(child, predicate);
		predicate->Release();
		child->Release();
		child = filtered;
	}
	CExpression *pexprApplyPred = true_predicate ? CUtils::PexprScalarConstBool(mp, true)
		: fix.PexprPredAtom((*pdrgpcrOuter)[1]);
	CExpressionArray *pdrgpexprOr = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprOr->Append(fix.PexprPredAtom((*pdrgpcrOuter)[0]));
	pdrgpexprOr->Append(fix.PexprPredAtom((*pdrgpcrInner)[0]));
	CExpression *pexprFilterPred = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopOr),
		pdrgpexprOr);
	CExpression *pexprFilteredInner =
		fix.PexprLogicalSelect(pexprInner, pexprFilterPred);
	CColRefArray *pdrgpcrApplyInner = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrApplyInner->Append((*pdrgpcrInner)[0]);
	pexprOuter->AddRef();
	pexprFilteredInner->AddRef();
	pexprApplyPred->AddRef();
	CExpression *pexprApply =
		CUtils::PexprLogicalApply<CLogicalLeftSemiCorrelatedApply>(
			mp, pexprOuter, pexprFilteredInner, pdrgpcrApplyInner,
			COperator::EopScalarSubqueryExists, pexprApplyPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	// A captured result cannot be replaced by the connective being checked.
	if (!scope && !true_predicate)
	{
		for (ULONG i = 0; i < prule->Pdrgpcon()->Size(); ++i)
		{
			const auto *guard = (*prule->Pdrgpcon())[i];
			if (guard->Edslcon() != EdslconPredicateAnd) continue;
			auto *out = (*guard->Pdrgpsym())[0];
			CAutoRef<CDSLModel> conflict(GPOS_NEW(mp) CDSLModel(mp));
			const CDSLConstraint *failed = nullptr;
			if (!CDSLMatcher(mp, prule).FMatch(prule->PfragSrc()->PopRoot(), pexprApply, conflict.Value()) ||
				!conflict->FBind(out, pexprFilterPred) || checker.FCheck(prule, conflict.Value(), &failed) ||
				failed != guard || conflict->PexprPred(out) != pexprFilterPred)
				eres = GPOS_FAILED;
		}
	}
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		CExpressionArray *pdrgpexprConjuncts = nullptr;
		if (nullptr != pexprTarget)
		{
			pdrgpexprConjuncts =
				CPredicateUtils::PdrgpexprConjuncts(mp, (*pexprTarget)[2]);
		}
		const BOOL simplified = true_predicate;
		if (residual ? nullptr != pexprTarget : (nullptr == pexprTarget ||
			COperator::EopLogicalLeftSemiJoin !=
				pexprTarget->Pop()->Eopid() ||
			nullptr == pdrgpexprConjuncts || (simplified ? 1UL : 2UL) != pdrgpexprConjuncts->Size() ||
			(!simplified && !(*pdrgpexprConjuncts)[0]->Matches(pexprApplyPred)) ||
			!(*pdrgpexprConjuncts)[simplified ? 0 : 1]->Matches(pexprFilterPred)))
		{
			eres = GPOS_FAILED;
		}
		CRefCount::SafeRelease(pdrgpexprConjuncts);
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprFilteredInner->Release();
	pexprApplyPred->Release();
	pexprFilterPred->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

static GPOS_RESULT
EresTestPredicateAndBuildsAntiJoinCondition(const CHAR *rule)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, rule);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("anti_predicate_and_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("anti_predicate_and_inner", 2, &pdrgpcrInner);
	CExpression *pexprApplyPred = fix.PexprPredAtom((*pdrgpcrOuter)[1]);
	CExpressionArray *pdrgpexprOr = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprOr->Append(fix.PexprPredAtom((*pdrgpcrOuter)[0]));
	pdrgpexprOr->Append(fix.PexprPredAtom((*pdrgpcrInner)[0]));
	CExpression *pexprFilterPred = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopOr),
		pdrgpexprOr);
	CExpression *pexprFilteredInner =
		fix.PexprLogicalSelect(pexprInner, pexprFilterPred);
	CColRefArray *pdrgpcrApplyInner = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrApplyInner->Append((*pdrgpcrInner)[0]);
	pexprOuter->AddRef();
	pexprFilteredInner->AddRef();
	pexprApplyPred->AddRef();
	CExpression *pexprApply =
		CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApply>(
			mp, pexprOuter, pexprFilteredInner, pdrgpcrApplyInner,
			COperator::EopScalarSubqueryNotExists, pexprApplyPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		CExpressionArray *pdrgpexprConjuncts = nullptr;
		if (nullptr != pexprTarget)
		{
			pdrgpexprConjuncts =
				CPredicateUtils::PdrgpexprConjuncts(mp, (*pexprTarget)[2]);
		}
		if (nullptr == pexprTarget ||
			COperator::EopLogicalLeftAntiSemiJoin !=
				pexprTarget->Pop()->Eopid() ||
			nullptr == pdrgpexprConjuncts || 2 != pdrgpexprConjuncts->Size() ||
			!(*pdrgpexprConjuncts)[0]->Matches(pexprApplyPred) ||
			!(*pdrgpexprConjuncts)[1]->Matches(pexprFilterPred))
		{
			eres = GPOS_FAILED;
		}
		CRefCount::SafeRelease(pdrgpexprConjuncts);
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprFilteredInner->Release();
	pexprApplyPred->Release();
	pexprFilterPred->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_PredicateAndBuildsSemiJoinCondition()
{
	// Compare legacy and explicit construction on the same captured predicates.
	const CHAR *rules[] = {
		GPOPT_DSL_SEMI_APPLY_FILTER_TO_JOIN_RULE,
		"SemiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"
		"SemiJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"
		"t2 := t0;"
		"t3 := t1;"
		"p2 := And(p0,p1);"
		"AttrsEq(a2,a4);"
		"AttrsUnion(a5,a0,a4);"
		"AttrsUnion(a6,a1,a3);"
		"AttrsSub(a0,t0);"
		"AttrsSub(a1,t1);"
		"AttrsSub(a3,t1);"
		"AttrsSub(a4,t0);"
		"Deterministic(p0);"
		"Deterministic(p1);"
		"ErrorFree(p0);"
		"ErrorFree(p1);Deterministic(p2);ErrorFree(p2)"
		,
		"SemiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"
		"SemiJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1);PredicateAnd(p2,p0,p1);"
		"AttrsEq(a2,a4);AttrsUnion(a5,a0,a4);AttrsUnion(a6,a1,a3);"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a3,t1);AttrsSub(a4,t0);"
		"Deterministic(p0);Deterministic(p1);Deterministic(p2);"
		"ErrorFree(p0);ErrorFree(p1);ErrorFree(p2)"
	};
	for (const CHAR *rule : rules)
	{
		for (ULONG scope = 0; scope < 4; ++scope)
			if (GPOS_OK != EresTestPredicateAndBuildsSemiJoinCondition(rule, scope))
				return GPOS_FAILED;
		// Both constructors remove neutral TRUE without changing the complete
		// correlated filter predicate or its operand nesting.
		if (GPOS_OK != EresTestPredicateAndBuildsSemiJoinCondition(rule, 0, true))
			return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_PredicateAndBuildsAntiJoinCondition()
{
	// Compare legacy and explicit construction on the same captured predicates.
	const CHAR *rules[] = {
		GPOPT_DSL_ANTI_APPLY_FILTER_TO_JOIN_RULE,
		"AntiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"
		"AntiJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"
		"t2 := t0;"
		"t3 := t1;"
		"p2 := And(p0,p1);"
		"AttrsEq(a2,a4);"
		"AttrsUnion(a5,a0,a4);"
		"AttrsUnion(a6,a1,a3);"
		"AttrsSub(a0,t0);"
		"AttrsSub(a1,t1);"
		"AttrsSub(a3,t1);"
		"AttrsSub(a4,t0);"
		"Deterministic(p0);"
		"Deterministic(p1);"
		"ErrorFree(p0);"
		"ErrorFree(p1);Deterministic(p2);ErrorFree(p2)"
		,
		"AntiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"
		"AntiJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1);PredicateAnd(p2,p0,p1);"
		"AttrsEq(a2,a4);AttrsUnion(a5,a0,a4);AttrsUnion(a6,a1,a3);"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a3,t1);AttrsSub(a4,t0);"
		"Deterministic(p0);Deterministic(p1);Deterministic(p2);"
		"ErrorFree(p0);ErrorFree(p1);ErrorFree(p2)"
	};
	for (const CHAR *rule : rules)
	{
		if (GPOS_OK != EresTestPredicateAndBuildsAntiJoinCondition(rule))
			return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_ExistentialApplyCorrelations()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	// The fourth Apply slot describes the original RHS, before a correlated
	// existence plan folds ON into a Select with new local references.
	auto check = [&](const CHAR *text, BOOL semi, BOOL fallible, BOOL mismatch) {
		CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text));
		if (!rule.Value()) return false;

		CColRefArray *columns = nullptr;
		auto *left = fix.PexprLogicalGet("outer", 1, &columns);
		auto *right = fix.PexprLogicalGet("inner", 1);
		if (fallible)
			right = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), right);
		COperator *op = nullptr;
		if (semi) op = GPOS_NEW(mp) CLogicalLeftSemiJoin(mp);
		else op = GPOS_NEW(mp) CLogicalLeftAntiSemiJoin(mp);
		auto *on = rule->FUsesTypedBindings() ? fix.PexprEqConst((*columns)[0], 1) :
			CUtils::PexprScalarConstBool(mp, true);
		CAutoRef<CExpression> source(GPOS_NEW(mp) CExpression(mp, op, left, right, on));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		if (!CDSLMatcher(mp, rule.Value()).FMatch(rule->PfragSrc()->PopRoot(),
				source.Value(), model.Value()) ||
			!CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()))
			return false;

		CAutoRef<CExpression> result(CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
		if (mismatch) return !result.Value();
		if (!result.Value()) return false;
		const auto id = result->Pop()->Eopid();
		if (fallible)
			return id == (semi ? COperator::EopLogicalLeftSemiCorrelatedApply :
				COperator::EopLogicalLeftAntiSemiCorrelatedApply);
		return id == (semi ? COperator::EopLogicalLeftSemiApply : COperator::EopLogicalLeftAntiSemiApply) &&
			0 == (*result)[1]->DeriveOuterReferences()->Size() && (*result)[2]->Matches(on);
	};

	if (!check(GPOPT_DSL_BUILD_UNCORRELATED_SEMI_APPLY_RULE, true, false, false)) return GPOS_FAILED;
	for (BOOL semi : {false, true})
	{
		const std::string kind = semi ? "Semi" : "Anti";
		const std::string prefix = kind + "Join<p0 a0 a1>(Input<t0>,Input<t1>)|" +
			kind + "Apply<p1 a2 a3 a4>(Input<t2>,Input<t3>)|"
			"t2 := t0;t3 := t1;p1 := p0;a2 := a0;a3 := a1;a4 := ";
		for (BOOL fallible : {false, true})
		{
			if (!check((prefix + "a1").c_str(), semi, fallible, false) ||
				!check((prefix + "a0").c_str(), semi, fallible, true))
				return GPOS_FAILED;
		}
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_UncorrelatedSemiApplyBuildsSemiJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_UNCORRELATED_SEMI_APPLY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("apply_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("apply_inner", 2, &pdrgpcrInner);
	pexprOuter->AddRef();
	pexprInner->AddRef();
	CExpression *pexprApply =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(
			mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryExists);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CColRefArray *pdrgpcrCorrelations =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[3]);
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pdrgpcrCorrelations ||
			0 != pdrgpcrCorrelations->Size() || nullptr == pexprTarget ||
			COperator::EopLogicalLeftSemiJoin !=
				pexprTarget->Pop()->Eopid() ||
			!(*pexprTarget)[2]->Matches((*pexprApply)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	// IN/ANY is an operator tag on the same positive semi-apply semantics.
	// Reuse the exact template and constraints rather than duplicating a rule.
	pexprOuter->AddRef();
	pexprInner->AddRef();
	CExpression *pexprApplyIn =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryAny);
	CDSLModel *pmodelApplyIn = GPOS_NEW(mp) CDSLModel(mp);
	CExpression *pexprApplyInTarget = nullptr;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApplyIn,
						pmodelApplyIn) ||
		!checker.FCheck(prule, pmodelApplyIn))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprApplyInTarget =
			instantiator.PexprInstantiate(prule, pmodelApplyIn);
		if (nullptr == pexprApplyInTarget ||
			COperator::EopLogicalLeftSemiJoin !=
				pexprApplyInTarget->Pop()->Eopid() ||
			!(*pexprApplyInTarget)[2]->Matches((*pexprApplyIn)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	// Source structure requires a literal match. A target-only constructor
	// must not disable the complete-predicate IN view used to capture p0.
	for (BOOL source_pattern : {false, true})
	{
		const std::string text = std::string("SemiApply<") +
			(source_pattern ? "Not(Not(p0))" : "p0") +
			" a0 a1 a2>(Input<t0>,Input<t1>)|SemiJoin<" +
			(source_pattern ? "p3" : "Not(Not(p3))") +
			" a3 a4>(Input<t2>,Input<t3>)|"
			"t2 := t0;t3 := t1;a3 := a0;a4 := a1;p3 := p0;AttrsEmpty(a2)";
		CWStringDynamic parse_error(mp);
		CDSLRule *structural = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &parse_error);
		if (nullptr == structural)
			GPOS_TRACE_FORMAT("IN view parse: %ls", parse_error.GetBuffer());
		CDSLModel *structural_model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = nullptr != structural && CDSLMatcher(mp, structural).FMatch(
			structural->PfragSrc()->PopRoot(), pexprApplyIn, structural_model);
		if (nullptr == structural || source_pattern == matched)
		{
			GPOS_TRACE_FORMAT("IN view source_pattern=%d matched=%d", source_pattern, matched);
			eres = GPOS_FAILED;
		}
		if (!source_pattern && nullptr != structural)
		{
			CExpression *built = CDSLInstantiator(mp).PexprInstantiate(structural, structural_model);
			if (nullptr == built || !(*(*(*built)[2])[0])[0]->Matches((*pexprApplyIn)[2]))
			{
				GPOS_TRACE_FORMAT("IN target construction null=%d", nullptr == built);
				eres = GPOS_FAILED;
			}
			CRefCount::SafeRelease(built);
		}
		structural_model->Release();
		CRefCount::SafeRelease(structural);
	}

	// The same template must expose, and therefore reject, an actual reference
	// from the inner subtree to the current outer input.
	CExpression *pexprCorrelation =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprCorrelatedInner =
		fix.PexprLogicalSelect(pexprInner, pexprCorrelation);
	pexprCorrelation->Release();
	pexprOuter->AddRef();
	pexprCorrelatedInner->AddRef();
	CExpression *pexprCorrelatedApply =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(
			mp, pexprOuter, pexprCorrelatedInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryExists);
	CDSLModel *pmodelCorrelated = GPOS_NEW(mp) CDSLModel(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprCorrelatedApply,
						pmodelCorrelated) ||
		checker.FCheck(prule, pmodelCorrelated))
	{
		eres = GPOS_FAILED;
	}

	pmodelCorrelated->Release();
	pexprCorrelatedApply->Release();
	pexprCorrelatedInner->Release();
	CRefCount::SafeRelease(pexprApplyInTarget);
	pmodelApplyIn->Release();
	pexprApplyIn->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_UncorrelatedInnerApplyBuildsInnerJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_UNCORRELATED_INNER_APPLY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("inner_apply_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("inner_apply_inner", 2, &pdrgpcrInner);
	pexprOuter->AddRef();
	pexprInner->AddRef();
	CExpression *pexprApply = CUtils::PexprLogicalApply<CLogicalInnerApply>(
		mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
		COperator::EopScalarSubquery);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CColRefArray *pdrgpcrCorrelations =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[3]);
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pdrgpcrCorrelations ||
			0 != pdrgpcrCorrelations->Size() || nullptr == pexprTarget ||
			COperator::EopLogicalInnerJoin != pexprTarget->Pop()->Eopid() ||
			!(*pexprTarget)[2]->Matches((*pexprApply)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	CExpression *pexprCorrelation =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprCorrelatedInner =
		fix.PexprLogicalSelect(pexprInner, pexprCorrelation);
	pexprCorrelation->Release();
	pexprOuter->AddRef();
	pexprCorrelatedInner->AddRef();
	CExpression *pexprCorrelatedApply =
		CUtils::PexprLogicalApply<CLogicalInnerApply>(
			mp, pexprOuter, pexprCorrelatedInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubquery);
	CDSLModel *pmodelCorrelated = GPOS_NEW(mp) CDSLModel(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprCorrelatedApply,
						pmodelCorrelated) ||
		checker.FCheck(prule, pmodelCorrelated))
	{
		eres = GPOS_FAILED;
	}

	pmodelCorrelated->Release();
	pexprCorrelatedApply->Release();
	pexprCorrelatedInner->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_UncorrelatedLeftOuterApplyBuildsLeftJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, GPOPT_DSL_UNCORRELATED_LEFT_OUTER_APPLY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("left_apply_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("left_apply_inner", 2, &pdrgpcrInner);
	pexprOuter->AddRef();
	pexprInner->AddRef();
	CExpression *pexprApply =
		CUtils::PexprLogicalApply<CLogicalLeftOuterApply>(
			mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubquery);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CColRefArray *pdrgpcrCorrelations =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[3]);
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pdrgpcrCorrelations ||
			0 != pdrgpcrCorrelations->Size() || nullptr == pexprTarget ||
			COperator::EopLogicalLeftOuterJoin !=
				pexprTarget->Pop()->Eopid() ||
			!(*pexprTarget)[2]->Matches((*pexprApply)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	CExpression *pexprCorrelation =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprCorrelatedInner =
		fix.PexprLogicalSelect(pexprInner, pexprCorrelation);
	pexprCorrelation->Release();
	pexprOuter->AddRef();
	pexprCorrelatedInner->AddRef();
	CExpression *pexprCorrelatedApply =
		CUtils::PexprLogicalApply<CLogicalLeftOuterApply>(
			mp, pexprOuter, pexprCorrelatedInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubquery);
	CDSLModel *pmodelCorrelated = GPOS_NEW(mp) CDSLModel(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprCorrelatedApply,
						pmodelCorrelated) ||
		checker.FCheck(prule, pmodelCorrelated))
	{
		eres = GPOS_FAILED;
	}

	pmodelCorrelated->Release();
	pexprCorrelatedApply->Release();
	pexprCorrelatedInner->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_UncorrelatedAntiApplyBuildsAntiJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_UNCORRELATED_ANTI_APPLY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("anti_apply_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("anti_apply_inner", 2, &pdrgpcrInner);
	pexprOuter->AddRef();
	pexprInner->AddRef();
	CExpression *pexprApply =
		CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApply>(
			mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryNotExists);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CColRefArray *pdrgpcrCorrelations =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[3]);
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pdrgpcrCorrelations ||
			0 != pdrgpcrCorrelations->Size() || nullptr == pexprTarget ||
			COperator::EopLogicalLeftAntiSemiJoin !=
				pexprTarget->Pop()->Eopid() ||
			!(*pexprTarget)[2]->Matches((*pexprApply)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	CExpression *pexprCorrelation =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprCorrelatedInner =
		fix.PexprLogicalSelect(pexprInner, pexprCorrelation);
	pexprCorrelation->Release();
	pexprOuter->AddRef();
	pexprCorrelatedInner->AddRef();
	CExpression *pexprCorrelatedApply =
		CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApply>(
			mp, pexprOuter, pexprCorrelatedInner, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryNotExists);
	CDSLModel *pmodelCorrelated = GPOS_NEW(mp) CDSLModel(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprCorrelatedApply,
						pmodelCorrelated) ||
		checker.FCheck(prule, pmodelCorrelated))
	{
		eres = GPOS_FAILED;
	}

	pmodelCorrelated->Release();
	pexprCorrelatedApply->Release();
	pexprCorrelatedInner->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

// Exercise the target constructor without registering the reverse rewrite.
static GPOS_RESULT
CheckNotInApplyTarget(CMemoryPool *mp, CExpression *input, const CHAR *text,
                      CExpression *expected, CColRef *selected)
{
	CAutoRef<CDSLRule> rule(PdslruleParseLocal(mp, text));
	GPOS_UNITTEST_ASSERT(rule.Value());
	CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
	GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule.Value()).FMatch(
		rule->PfragSrc()->PopRoot(), input, model.Value()));
	GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule.Value(), model.Value()));
	CAutoRef<CExpression> rebuilt(
		CDSLInstantiator(mp).PexprInstantiate(rule.Value(), model.Value()));
	if (!expected) return rebuilt.Value() ? GPOS_FAILED : GPOS_OK;
	GPOS_UNITTEST_ASSERT(rebuilt.Value() && rebuilt->Pop()->Eopid() == expected->Pop()->Eopid());
	auto *apply = CLogicalApply::PopConvert(rebuilt->Pop());
	GPOS_UNITTEST_ASSERT(apply->PdrgPcrInner() && 1 == apply->PdrgPcrInner()->Size() &&
		(*apply->PdrgPcrInner())[0] == selected &&
		COperator::EopScalarSubqueryAll == apply->EopidOriginSubq());
	CAutoRef<UlongToColRefMap> map(GPOS_NEW(mp) UlongToColRefMap(mp));
	CAutoRef<CExpression> copy(rebuilt->PexprCopyWithRemappedColumns(mp, map.Value(), false));
	GPOS_UNITTEST_ASSERT(copy->Matches(rebuilt.Value()));
	for (ULONG i = 0; i < 3; ++i)
		GPOS_UNITTEST_ASSERT((*copy)[i]->Matches((*expected)[i]));
	return GPOS_OK;
}

static GPOS_RESULT
EresTestUncorrelatedNotInApply(const CHAR *rule, BOOL reject = false,
							 BOOL unsafe_input = false)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, rule);
	if (nullptr == prule)
		return GPOS_FAILED;

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("not_in_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("not_in_inner", 2, &pdrgpcrInner);
	if (unsafe_input)
		pexprInner = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), pexprInner);
	CExpression *pexprViolation =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	pexprOuter->AddRef();
	pexprInner->AddRef();
	pexprViolation->AddRef();
	CExpression *pexprApply = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftAntiSemiApplyNotIn(mp), pexprOuter,
		pexprInner, pexprViolation);
	pexprViolation->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	const BOOL matched =
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel);
	if (unsafe_input)
	{
		eres = matched ? GPOS_FAILED : GPOS_OK;
	}
	else if (!matched ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CExpression *pexprLogicalAll = pmodel->PexprPred((*pdrgpsym)[0]);
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprLogicalAll ||
			pexprLogicalAll->Matches((*pexprApply)[2]) ||
			(reject ? nullptr != pexprTarget : nullptr == pexprTarget ||
			COperator::EopLogicalLeftAntiSemiJoinNotIn !=
				pexprTarget->Pop()->Eopid() ||
			!(*pexprTarget)[2]->Matches((*pexprApply)[2])))
		{
			eres = GPOS_FAILED;
		}
		else if (!reject && prule->FUsesTypedBindings())
		{
			eres = CheckNotInApplyTarget(mp, pexprTarget,
				"AntiJoinNotIn<p0 a0 a1>(Input<t0>,Input<t1>)|"
				"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Input<t1>)|AttrsEmpty(a2)",
				pexprApply, (*pdrgpcrInner)[0]);
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_UncorrelatedNotInApplyBuildsNotInJoin()
{
	const CHAR *rules[] = {
		GPOPT_DSL_UNCORRELATED_NOT_IN_APPLY_RULE,
		"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"
		"AntiJoinNotIn<p0 a0 a1>(Input<t0>,Input<t1>)|AttrsEmpty(a2);"
		"AttrsSub(p0,t0,t1);ErrorFree(t1);Deterministic(t1);ErrorFree(p0);Deterministic(p0)"
	};
	for (const CHAR *rule : rules)
	{
		if (GPOS_OK != EresTestUncorrelatedNotInApply(rule))
			return GPOS_FAILED;
		// A safe comparison does not discharge a fallible RHS cardinality check.
		if (GPOS_OK != EresTestUncorrelatedNotInApply(rule, false, true))
			return GPOS_FAILED;
	}
	// Parsing a Boolean expression does not certify it as an invertible ALL
	// comparison. The shared NOT IN constructor must still reject it.
	return EresTestUncorrelatedNotInApply(
		"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"
		"AntiJoinNotIn<p1 a3 a4>(Input<t2>,Input<t3>)|"
		"t2 := t0;t3 := t1;p1 := Not(p0);a3 := a0;a4 := a1;"
		"AttrsEmpty(a2)", true);
}

static GPOS_RESULT
CheckIndependentSemiJoinMemo(CXform::EXformId native, BOOL enable_dsl, BOOL reads_right)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CAutoTraceFlag preserve(EopttracePreserveOpsForDSL, true);
	CAutoTraceFlag trace(EopttracePrintDSLRule, true);
	const BOOL not_in = native == CXform::ExfLeftAntiSemiJoinNotIn2CrossProduct;
	const auto rule_shell = not_in ? CXform::ExfDSLRuleAll : CXform::ExfDSLRuleInSub;
	CAutoTraceFlag shell(GPOPT_DISABLE_XFORM_TF(rule_shell), !enable_dsl);
	CAutoTraceFlag disable(GPOPT_DISABLE_XFORM_TF(native), true);
	CDSLRuleEngine *rules = CDSLRuleEngine::Instance();
	const auto root = not_in ? COperator::EopLogicalLeftAntiSemiJoinNotIn : COperator::EopLogicalLeftSemiJoin;
	const auto *candidates = rules->PdrgpruleForRoot(root);
	const CDSLRule *rule = nullptr;
	for (ULONG i = 0; i < candidates->Size(); ++i)
	{
		if (0 == std::strcmp((*candidates)[i]->SzIdentity(), not_in ? "32e7c1e66aa23b61" : "be07607876138dbc"))
		{
			rule = (*candidates)[i];
			break;
		}
	}
	GPOS_UNITTEST_ASSERT(nullptr != rule);

	// The SQL translator normally projects the RHS value into a fresh column.
	// Vary only the owner of the second comparison column.
	const auto values = [&]() {
		CColRefArray *cols = GPOS_NEW(mp) CColRefArray(mp);
		IDatumArray *row = GPOS_NEW(mp) IDatumArray(mp);
		for (INT value : {1, 2})
		{
			cols->Append(fixture.PcrCreateInt4("value"));
			CAutoRef<CExpression> literal(CUtils::PexprScalarConstInt4(mp, value));
			IDatum *datum = CScalarConst::PopConvert(literal->Pop())->GetDatum();
			datum->AddRef();
			row->Append(datum);
		}
		IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
		rows->Append(row);
		return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(mp, cols, rows));
	};
	CExpression *left = values();
	CExpression *right = values();
	auto *cols = CLogicalConstTableGet::PopConvert(left->Pop())->PdrgpcrOutput();
	auto *rhs = CLogicalConstTableGet::PopConvert(right->Pop())->PdrgpcrOutput();
	COperator *op = not_in ? static_cast<COperator *>(GPOS_NEW(mp) CLogicalLeftAntiSemiJoinNotIn(mp))
                           : GPOS_NEW(mp) CLogicalLeftSemiJoin(mp);
	CAutoRef<CExpression> join(GPOS_NEW(mp) CExpression(mp, op, left, right,
		fixture.PexprEqPred((*cols)[0], reads_right ? (*rhs)[1] : (*cols)[1])));
	CExpressionHandle handle(mp);
	handle.Attach(join.Value());
	CXform *xform = CXformFactory::Pxff()->Pxf(native);
	GPOS_UNITTEST_ASSERT((xform->Exfp(handle) != CXform::ExfpNone) == !reads_right);
	if (!not_in && !reads_right)
	{
		CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
		CAutoRef<CXformResult> result(GPOS_NEW(mp) CXformResult(mp));
		xform->Transform(context.Value(), result.Value(), join.Value());
		GPOS_UNITTEST_ASSERT(result->Size() == 1);
		CExpression *alternative = (*result->Pdrgpexpr())[0];
		GPOS_UNITTEST_ASSERT(alternative->Pop()->Eopid() == COperator::EopLogicalInnerJoin &&
			(*alternative)[1]->Pop()->Eopid() == COperator::EopLogicalLimit);
	}
	CAutoRef<ULongPtrArray> ids(GPOS_NEW(mp) ULongPtrArray(mp));
	ids->Append(GPOS_NEW(mp) ULONG((*cols)[0]->Id()));
	CAutoRef<CMDNameArray> names(GPOS_NEW(mp) CMDNameArray(mp));
	names->Append(GPOS_NEW(mp) CMDName(mp, (*cols)[0]->Name().Pstr()));
	CAutoP<CQueryContext> query(CQueryContext::PqcGenerate(
		mp, join.Value(), ids.Value(), names.Value(), true));
	CEngine engine(mp);
	engine.Init(query.Value(), nullptr);
	engine.Optimize();
	CAutoRef<CExpression> plan(engine.PexprExtractPlan());
	GPOS_UNITTEST_ASSERT(nullptr != plan.Value() && plan->Pop()->FPhysical());
	const ULONG id = rules->UlRuleId(rule);
	const auto *counts = COptCtxt::PoctxtFromTLS()->PdrgDSLRuleTraceCounters()->Find(&id);
	// A right dependency rules out the independent pattern before evaluation.
	GPOS_UNITTEST_ASSERT((nullptr != counts && counts->UlAttempts() > 0) ==
		(enable_dsl && !reads_right));
	GPOS_UNITTEST_ASSERT((nullptr != counts && counts->m_memo_inserted > 0) ==
		(enable_dsl && !reads_right));
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresIndependentNotInMemo()
{
	for (BOOL enable_dsl : {false, true})
		for (BOOL reads_right : {false, true})
			if (GPOS_OK != CheckIndependentSemiJoinMemo(CXform::ExfLeftAntiSemiJoinNotIn2CrossProduct, enable_dsl, reads_right))
				return GPOS_FAILED;
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresIndependentSemiJoinMemo()
{
	for (BOOL enable_dsl : {false, true})
		for (BOOL reads_right : {false, true})
			if (GPOS_OK != CheckIndependentSemiJoinMemo(CXform::ExfLeftSemiJoin2CrossProduct, enable_dsl, reads_right))
				return GPOS_FAILED;
	return GPOS_OK;
}

static GPOS_RESULT
EresIndependentNotInRoutesAndMatches(const CHAR *rule, COperator::EOperatorId target_op)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, rule);
	if (nullptr == prule)
		return GPOS_FAILED;

	CExpressionArray *pdrgpexprProjected = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprProjected->Append(CUtils::PexprScalarConstInt4(mp, 1));
	pdrgpexprProjected->Append(CUtils::PexprScalarConstInt4(mp, 2));
	CExpression *pexprOuter = CUtils::PexprAddProjection(
		mp, CUtils::PexprLogicalCTGDummy(mp), pdrgpexprProjected);
	pdrgpexprProjected->Release();
	CExpression *pexprInner = CUtils::PexprLogicalCTGDummy(mp);
	CColRefArray *pdrgpcrOuter =
		pexprOuter->DeriveOutputColumns()->Pdrgpcr(mp);
	CExpression *pexprViolation =
		fix.PexprEqPred((*pdrgpcrOuter)[1], (*pdrgpcrOuter)[2]);
	pdrgpcrOuter->Release();
	pexprOuter->AddRef();
	pexprInner->AddRef();
	CExpression *pexprJoin = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftAntiSemiJoinNotIn(mp), pexprOuter,
		pexprInner, pexprViolation);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CXformSet *pxfs = CLogicalLeftAntiSemiJoinNotIn::PopConvert(
		pexprJoin->Pop())->PxfsCandidates(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres =
		pxfs->Get(CXform::ExfDSLRuleAll) &&
			matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel) &&
			checker.FCheck(prule, pmodel)
		? GPOS_OK
		: GPOS_FAILED;
	if (GPOS_OK == eres)
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget || target_op != pexprTarget->Pop()->Eopid())
		{
			eres = GPOS_FAILED;
		}
		else if (COperator::EopLogicalCTEAnchor == target_op)
		{
			CExpression *next = (*pexprTarget)[0];
			if (COperator::EopLogicalCTEAnchor != next->Pop()->Eopid() ||
				COperator::EopLogicalUnionAll != (*next)[0]->Pop()->Eopid())
				eres = GPOS_FAILED;
		}
		else if (COperator::EopLogicalLimit != (*pexprTarget)[1]->Pop()->Eopid() ||
				 COperator::EopScalarBooleanTest != (*pexprTarget)[2]->Pop()->Eopid() ||
				 CScalarBooleanTest::EbtIsNotTrue !=
					 CScalarBooleanTest::PopConvert((*pexprTarget)[2]->Pop())->Ebt())
		{
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pxfs->Release();
	pmodel->Release();
	pexprJoin->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_IndependentNotInRoutesAndMatches()
{
	for (const CHAR *rule : {GPOPT_DSL_INDEPENDENT_NOT_IN_EXPANSION_RULE,
		"AntiJoinNotIn<p0 a0 a1>(Input<t0>,Input<t1>)|"
		"Union<a2 s0 a3 a4>(Exists(Filter<p1 a5>(Input<t2>),Input<t3>),"
		"NotExists(Input<t4>,Input<t5>))|"
		"t2 := t0;t4 := t0;TableShared(t2,t4);"
		"t3 := t1;t5 := t1;TableShared(t3,t5);"
		"p1 := p0;a5 := a0;AttrsSub(a0,t0);AttrsEmpty(a1);"
		"OutputAttrs(a2,t0);SchemaFromAttrs(s0,a2);a3 := a2;"
		"a4 := a2;Deterministic(p0);ErrorFree(p0);ErrorFree(t1);ErrorFree(t0)"})
		if (GPOS_OK != EresIndependentNotInRoutesAndMatches(rule, COperator::EopLogicalCTEAnchor))
			return GPOS_FAILED;
	return EresIndependentNotInRoutesAndMatches(
		"AntiJoinNotIn<p0 a0 a1>(Input<t0>,Input<t1>)|"
		"AntiJoin<NotTrue(p0) a2 a3>(Input<t2>,Limit<n0 n1>(Input<t3>))|"
		"t2 := t0;t3 := t1;a2 := a0;a3 := a1;AttrsEmpty(a1);ScalarOne(n0);"
		"ScalarZero(n1);Deterministic(p0);ErrorFree(p0);ErrorFree(t1)",
		COperator::EopLogicalLeftAntiSemiJoin);
}

static GPOS_RESULT
EresTestCorrelatedNotInFilter(const CHAR *rule, BOOL reject = false,
                             BOOL ordinary = false)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, rule);
	if (nullptr == prule)
		return GPOS_FAILED;

	CColRefArray *pdrgpcrOuter = nullptr;
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("not_in_correlated_outer", 2, &pdrgpcrOuter);
	CExpression *pexprInner =
		fix.PexprLogicalGet("not_in_correlated_inner", 2, &pdrgpcrInner);
	CExpression *pexprViolation =
		fix.PexprEqPred((*pdrgpcrOuter)[1], (*pdrgpcrInner)[1]);
	CExpression *pexprComparison =
		CDSLMatchView::PexprInverseComparison(mp, pexprViolation);
	CExpression *pexprQualifier =
		fix.PexprEqPred((*pdrgpcrOuter)[0], (*pdrgpcrInner)[0]);
	CExpression *pexprFilteredInner =
		fix.PexprLogicalSelect(pexprInner, pexprQualifier);
	pexprOuter->AddRef();
	pexprFilteredInner->AddRef();
	// Ordinary Apply stores the violation. Correlated Apply stores the ALL test.
	(ordinary ? pexprViolation : pexprComparison)->AddRef();
	CExpression *pexprApply = ordinary
		? CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApplyNotIn>(
			mp, pexprOuter, pexprFilteredInner, (*pdrgpcrInner)[1],
			COperator::EopScalarSubqueryAll, pexprViolation)
		: CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApplyNotIn>(
			mp, pexprOuter, pexprFilteredInner, (*pdrgpcrInner)[1],
			COperator::EopScalarSubqueryAll, pexprComparison);

	if (ordinary)
	{
		// The SQL handler chooses correlated Apply for this filter. Exercise
		// the native decorrelator on the same non-nullable input as the DSL.
		auto *xform = CXformFactory::Pxff()->Pxf(
			CXform::ExfLeftAntiSemiApplyNotIn2LeftAntiSemiJoinNotIn);
		CExpressionHandle handle(mp);
		handle.Attach(pexprApply);
		GPOS_UNITTEST_ASSERT(CXform::ExfpNone != xform->Exfp(handle));
		CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
		CAutoRef<CXformResult> result(GPOS_NEW(mp) CXformResult(mp));
		xform->Transform(context.Value(), result.Value(), pexprApply);
		GPOS_UNITTEST_ASSERT(1 == result->Size());
		auto *join = (*result->Pdrgpexpr())[0];
		GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftAntiSemiJoinNotIn == join->Pop()->Eopid() &&
			(*join)[0]->Matches(pexprOuter) && (*join)[1]->Matches(pexprInner));
		CAutoRef<CExpression> on(CPredicateUtils::PexprConjunction(mp, pexprViolation, pexprQualifier));
		GPOS_UNITTEST_ASSERT(CUtils::Equals(on.Value(), (*join)[2]));
	}

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprApply, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (reject)
		{
			eres = nullptr == pexprTarget ? GPOS_OK : GPOS_FAILED;
		}
		else
		{
			CExpressionArray *pdrgpexprConjuncts = nullptr;
			if (nullptr != pexprTarget)
			{
				pdrgpexprConjuncts =
					CPredicateUtils::PdrgpexprConjuncts(mp, (*pexprTarget)[2]);
			}
			if (nullptr == pexprTarget || !(*pexprTarget)[0]->Matches(pexprOuter) ||
				COperator::EopLogicalLeftAntiSemiJoinNotIn !=
					pexprTarget->Pop()->Eopid() ||
				nullptr == pdrgpexprConjuncts ||
				2 != pdrgpexprConjuncts->Size() ||
				!(*pdrgpexprConjuncts)[0]->Matches(pexprViolation) ||
				COperator::EopScalarBooleanTest != (*pdrgpexprConjuncts)[1]->Pop()->Eopid() ||
				CScalarBooleanTest::EbtIsTrue != CScalarBooleanTest::PopConvert(
					(*pdrgpexprConjuncts)[1]->Pop())->Ebt() ||
				!(*(*pdrgpexprConjuncts)[1])[0]->Matches(pexprQualifier) ||
				!(*pexprTarget)[1]->Matches(pexprInner))
			{
				eres = GPOS_FAILED;
			}
			CRefCount::SafeRelease(pdrgpexprConjuncts);
			if (GPOS_OK == eres)
			{
				UlongToColRefMap *colrefMapping =
					GPOS_NEW(mp) UlongToColRefMap(mp);
				CExpression *pexprCopy =
					pexprTarget->PexprCopyWithRemappedColumns(
						mp, colrefMapping, false /*must_exist*/);
				colrefMapping->Release();
				CExpression *pexprCopyComparison =
					CLogicalLeftAntiSemiJoinNotIn::PopConvert(pexprCopy->Pop())
						->PexprNotInComparison();
				if (nullptr == pexprCopyComparison ||
					!CUtils::Equals(pexprCopyComparison, pexprViolation))
				{
					eres = GPOS_FAILED;
				}
				pexprCopy->Release();
			}

			if (GPOS_OK == eres && !ordinary && prule->FUsesTypedBindings())
			{
				eres = CheckNotInApplyTarget(mp, pexprTarget,
					"AntiJoinNotIn<p0 a0 a1 p1 a2 a3>(Input<t0>,Input<t1>)|"
					"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a2>(Input<t1>))|"
					"AttrsSub(p0,t0,t1);AttrsSub(p1,t0,t1)",
					pexprApply, (*pdrgpcrInner)[1]);
				// Round-trip the captured Apply, then vary only the selected column.
				const CHAR *copy =
					"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"
					"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Input<t1>)|AttrsSub(p0,t0,t1)";
				if (GPOS_OK == eres)
					eres = CheckNotInApplyTarget(mp, pexprApply, copy, pexprApply, (*pdrgpcrInner)[1]);
				if (GPOS_OK == eres)
				{
					pexprOuter->AddRef();
					pexprFilteredInner->AddRef();
					pexprComparison->AddRef();
					CAutoRef<CExpression> wrong(
						CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApplyNotIn>(
							mp, pexprOuter, pexprFilteredInner, (*pdrgpcrInner)[0],
							COperator::EopScalarSubqueryAll, pexprComparison));
					eres = CheckNotInApplyTarget(mp, wrong.Value(), copy, nullptr, nullptr);
				}
			}

			// A subsequent DSL rule must recover comparison and qualifier after the
			// target enters the memo. Exercise the harder ordering explicitly: AND is
			// commutative, so put the qualifier before the comparison while retaining
			// the operator's semantic marker.
			const CHAR *typedIdentity =
				"AntiJoinNotIn<p0 a0 a1 p1 a2 a3>(Input<t0>,Input<t1>)|"
				"AntiJoinNotIn<p2 a4 a5 p3 a6 a7>(Input<t2>,Input<t3>)|"
				"t2 := t0;t3 := t1;p2 := p0;a4 := a0;a5 := a1;"
				"p3 := p1;a6 := a2;a7 := a3";
			CDSLRule *pruleIdentity = PdslruleParseLocal(
				mp, prule->Pexprdefs()->FHasBindings()
						? typedIdentity
						: GPOPT_DSL_QUALIFIED_NOT_IN_IDENTITY_RULE);
			CExpression *pexprReordered = nullptr;
			CDSLModel *pmodelIdentity = nullptr;
			if (GPOS_OK == eres && nullptr != pruleIdentity)
			{
				pexprQualifier->AddRef();
				CExpression *guard = GPOS_NEW(mp) CExpression(
					mp, GPOS_NEW(mp) CScalarBooleanTest(mp, CScalarBooleanTest::EbtIsTrue),
					pexprQualifier);
				CExpression *pexprReorderedPred =
					CPredicateUtils::PexprConjunction(mp, guard,
													  pexprViolation);
				guard->Release();
				pexprTarget->Pop()->AddRef();
				(*pexprTarget)[0]->AddRef();
				(*pexprTarget)[1]->AddRef();
				pexprReordered = GPOS_NEW(mp)
					CExpression(mp, pexprTarget->Pop(), (*pexprTarget)[0],
								(*pexprTarget)[1], pexprReorderedPred);
				pmodelIdentity = GPOS_NEW(mp) CDSLModel(mp);
				CDSLMatcher matcherIdentity(mp, pruleIdentity);
				CDSLSymbolArray *pdrgpsymIdentity =
					pruleIdentity->PfragSrc()->PopRoot()->Pdrgpsym();
				if (!matcherIdentity.FMatch(
						pruleIdentity->PfragSrc()->PopRoot(), pexprReordered,
						pmodelIdentity) ||
					!CUtils::Equals(
						pmodelIdentity->PexprPred((*pdrgpsymIdentity)[0]),
						pexprComparison) ||
					!CUtils::Equals(
						pmodelIdentity->PexprPred((*pdrgpsymIdentity)[3]),
						pexprQualifier))
				{
					eres = GPOS_FAILED;
				}
				if (GPOS_OK == eres)
				{
					CDSLInstantiator next(mp);
					CExpression *rebuilt = next.PexprInstantiate(pruleIdentity, pmodelIdentity);
					if (nullptr == rebuilt || !CUtils::Equals(rebuilt, pexprTarget))
						eres = GPOS_FAILED;
					CRefCount::SafeRelease(rebuilt);
				}
				// Neither slot may bypass explicit source structure matching.
				for (const CHAR *clause : {";Not(p9) := p0", ";Not(p9) := p1"})
				{
					CDSLRule *structured = PdslruleParseLocal(
						mp, (std::string(typedIdentity) + clause).c_str());
					if (nullptr == structured)
					{
						eres = GPOS_FAILED;
						continue;
					}
					CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
					CDSLMatcher structuralMatcher(mp, structured);
					if (structuralMatcher.FMatch(
							structured->PfragSrc()->PopRoot(), pexprReordered,
							model))
						eres = GPOS_FAILED;
					model->Release();
					structured->Release();
				}
				// The marker alone cannot certify the qualifier's TRUE-only observation.
				pexprTarget->Pop()->AddRef();
				(*pexprTarget)[0]->AddRef();
				(*pexprTarget)[1]->AddRef();
				CExpression *unguarded = GPOS_NEW(mp) CExpression(
					mp, pexprTarget->Pop(), (*pexprTarget)[0], (*pexprTarget)[1],
					CPredicateUtils::PexprConjunction(mp, pexprQualifier, pexprViolation));
				CDSLModel *unguardedModel = GPOS_NEW(mp) CDSLModel(mp);
				if (matcherIdentity.FMatch(pruleIdentity->PfragSrc()->PopRoot(),
					unguarded, unguardedModel))
					eres = GPOS_FAILED;
				unguardedModel->Release();
				unguarded->Release();
			}
			else
			{
				eres = GPOS_FAILED;
			}
			CRefCount::SafeRelease(pmodelIdentity);
			CRefCount::SafeRelease(pexprReordered);
			CRefCount::SafeRelease(pruleIdentity);
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprApply->Release();
	pexprFilteredInner->Release();
	pexprViolation->Release();
	pexprComparison->Release();
	pexprQualifier->Release();
	pexprOuter->Release();
	pexprInner->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_CorrelatedNotInFilterBuildsQualifiedJoin()
{
	const CHAR *rules[] = {
		GPOPT_DSL_CORRELATED_NOT_IN_FILTER_RULE,
		"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a2>(Input<t1>))|"
		"AntiJoinNotIn<p2 a5 a6 p3 a7 a8>(Input<t2>,Input<t3>)|"
		"t2 := t0;t3 := t1;p2 := p0;a5 := a0;a6 := a1;p3 := p1;"
		"a7 := a2;a8 := a3;AttrsSub(p0,t0,t1);AttrsSub(p1,t1,t0);"
		"ErrorFree(t1);Deterministic(t1);ErrorFree(p0);Deterministic(p0);"
		"ErrorFree(p1);Deterministic(p1);OutputAttrs(a9,t0);DepsDisjoint(t1,a9)"
	};
	for (const CHAR *rule : rules)
		if (GPOS_OK != EresTestCorrelatedNotInFilter(rule))
			return GPOS_FAILED;
	if (GPOS_OK != EresTestCorrelatedNotInFilter(rules[1], false, true))
		return GPOS_FAILED;
	// The qualifier's union of dependencies is unchanged, but its partitions
	// are wrong. Reject it just as we reject wrong comparison partitions.
	for (const CHAR *partitions : {
		"a5 := a1;a6 := a0;a7 := a4;a8 := a3",
		"a5 := a0;a6 := a1;a7 := a3;a8 := a4"})
	{
		const std::string rule =
			"AntiApplyNotIn<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"
			"AntiJoinNotIn<p2 a5 a6 p3 a7 a8>(Input<t2>,Input<t3>)|"
			"t2 := t0;t3 := t1;p2 := p0;p3 := p1;" + std::string(partitions);
		if (GPOS_OK != EresTestCorrelatedNotInFilter(rule.c_str(), true))
			return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_ExplicitSemiJoinBindsCompletePredicate()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_SEMI_JOIN_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("t0", 2, &pdrgpcrLeft);
	CExpression *pexprRight = fix.PexprLogicalGet("t1", 2, &pdrgpcrRight);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	pexprLeft->AddRef();
	pexprRight->AddRef();
	pexprPred->AddRef();
	CExpression *pexprSemiJoin = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiJoin(mp), pexprLeft, pexprRight,
		pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSemiJoin,
						pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CExpression *pexprBound = pmodel->PexprPred((*pdrgpsym)[0]);
		CColRefArray *pdrgpcrBoundLeft =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
		CColRefArray *pdrgpcrBoundRight =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprBound || nullptr == pdrgpcrBoundLeft ||
			1 != pdrgpcrBoundLeft->Size() || nullptr == pdrgpcrBoundRight ||
			1 != pdrgpcrBoundRight->Size() || nullptr == pexprTarget ||
			COperator::EopLogicalLeftSemiJoin !=
				pexprTarget->Pop()->Eopid() ||
			!(*pexprTarget)[2]->Matches((*pexprSemiJoin)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprSemiJoin->Release();
	pexprLeft->Release();
	pexprRight->Release();
	prule->Release();
	return eres;
}

static GPOS_RESULT
EresTestFalseLeftJoinBuildsEmptyInput(const CHAR *text)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, text);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CExpression *pexprLeft = fix.PexprLogicalGet("t0", 2);
	CExpression *pexprRight = fix.PexprLogicalGet("t1", 2);
	CExpression *pexprFalse = CUtils::PexprScalarConstBool(mp, false);
	CExpression *pexprJoin =
		fix.PexprLogicalLeftOuterJoin(pexprLeft, pexprRight, pexprFalse);
	pexprFalse->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTarget ||
			COperator::EopLogicalLeftOuterJoin != pexprTarget->Pop()->Eopid() ||
			COperator::EopLogicalConstTableGet !=
				(*pexprTarget)[1]->Pop()->Eopid() ||
			0 != CLogicalConstTableGet::PopConvert((*pexprTarget)[1]->Pop())
					->Pdrgpdrgpdatum()
					->Size() ||
			!pexprRight->DeriveOutputColumns()->Equals(
				(*pexprTarget)[1]->DeriveOutputColumns()) ||
			!CUtils::FScalarConstFalse((*pexprTarget)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	// The same structure with TRUE must be rejected by PredicateFalse.
	CExpression *pexprTrue = CUtils::PexprScalarConstBool(mp, true);
	CExpression *pexprTrueJoin =
		fix.PexprLogicalLeftOuterJoin(pexprLeft, pexprRight, pexprTrue);
	pexprTrue->Release();
	CDSLModel *pmodelTrue = GPOS_NEW(mp) CDSLModel(mp);
	if (matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprTrueJoin,
					   pmodelTrue) &&
		checker.FCheck(prule, pmodelTrue))
	{
		eres = GPOS_FAILED;
	}

	// FALSE cannot erase a cardinality error in the discarded input.
	pexprRight->AddRef();
	CExpression *unsafeRight = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), pexprRight);
	CExpression *falsePredicate = CUtils::PexprScalarConstBool(mp, false);
	CExpression *unsafeJoin = fix.PexprLogicalLeftOuterJoin(
		pexprLeft, unsafeRight, falsePredicate);
	falsePredicate->Release();
	CDSLModel *unsafeModel = GPOS_NEW(mp) CDSLModel(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), unsafeJoin, unsafeModel) ||
		checker.FCheck(prule, unsafeModel))
	{
		eres = GPOS_FAILED;
	}
	unsafeModel->Release();
	unsafeJoin->Release();
	unsafeRight->Release();

	pmodelTrue->Release();
	pexprTrueJoin->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprJoin->Release();
	pexprLeft->Release();
	pexprRight->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_FalseLeftJoinBuildsEmptyInput()
{
	for (const CHAR *text : {
		GPOPT_DSL_FALSE_LEFT_JOIN_EMPTY_RULE,
		"LeftJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"
		"LeftJoin<p1 a2 a3>(Input<t2>,Empty<t3>)|"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);PredicateFalse(p0);"
		"t2 := t0;t3 := t1;p1 := p0;a2 := a0;a3 := a1;ErrorFree(t1)"})
	{
		if (GPOS_OK != EresTestFalseLeftJoinBuildsEmptyInput(text))
			return GPOS_FAILED;
	}
	// Empty is also a source constructor: a zero-column singleton is not an
	// empty relation. Keep this cardinality check independent of the schema.
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp, "Empty<t0>|Empty<t1>|t1 := t0");
	if (nullptr == rule)
		return GPOS_FAILED;
	BOOL valid = true;
	for (BOOL hasRow : {false, true})
	{
		IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
		if (hasRow)
			rows->Append(GPOS_NEW(mp) IDatumArray(mp));
		CExpression *source = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalConstTableGet(mp,
				GPOS_NEW(mp) CColRefArray(mp), rows));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		valid &= matched == !hasRow;
		if (matched)
		{
			CDSLInstantiator instantiator(mp);
			CExpression *target = instantiator.PexprInstantiate(rule, model);
			valid &= nullptr != target && target->Matches(source);
			CRefCount::SafeRelease(target);
		}
		model->Release();
		source->Release();
	}
	rule->Release();
	if (!valid)
		return GPOS_FAILED;
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_PredicateOnlyJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_JOIN_PREDICATE_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("t0", 2, &pdrgpcrLeft);
	CExpression *pexprRight = fix.PexprLogicalGet("t1", 2, &pdrgpcrRight);
	CExpression *pexprPred = fix.PexprPredAtom((*pdrgpcrLeft)[1]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);
	pexprPred->Release();

	CDSLMatcher matcher(mp);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	CDSLConstraintChecker checker(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel) ||
		!checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CExpression *pexprBound = pmodel->PexprPred((*pdrgpsym)[0]);
		CColRefArray *pdrgpcrBoundLeft =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
		CColRefArray *pdrgpcrBoundRight =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
		CDSLInstantiator inst(mp);
		pexprTarget = inst.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprBound || nullptr == pdrgpcrBoundLeft ||
			1 != pdrgpcrBoundLeft->Size() || nullptr == pdrgpcrBoundRight ||
			0 != pdrgpcrBoundRight->Size() || nullptr == pexprTarget ||
			!(*pexprTarget)[2]->Matches((*pexprJoin)[2]))
		{
			eres = GPOS_FAILED;
		}
	}

	// The same three-symbol template binds an equality as part of the complete
	// predicate; its own AttrsEmpty guard still rejects the right dependency.
	CExpression *pexprEq =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprEquiJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprEq);
	pexprEq->Release();
	CDSLModel *pmodelEqui = GPOS_NEW(mp) CDSLModel(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprEquiJoin,
							pmodelEqui) ||
		checker.FCheck(prule, pmodelEqui))
	{
		 eres = GPOS_FAILED;
	}

	// A non-equality predicate that depends on the right input still matches the
	// predicate-only shape, but must fail the generic AttrsEmpty applicability
	// guard.
	CExpression *pexprRightPred = fix.PexprPredAtom((*pdrgpcrRight)[1]);
	CExpression *pexprRightJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprRightPred);
	pexprRightPred->Release();
	CDSLModel *pmodelRight = GPOS_NEW(mp) CDSLModel(mp);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprRightJoin,
							pmodelRight) ||
		checker.FCheck(prule, pmodelRight))
	{
		eres = GPOS_FAILED;
	}

	pmodelRight->Release();
	pexprRightJoin->Release();
	pmodelEqui->Release();
	pexprEquiJoin->Release();
	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLJoinTest::EresUnittest_MatchBindsJoinKeys
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLJoinTest::EresUnittest_MatchBindsJoinKeys()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_JOIN_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CExpression *pexprLeft = nullptr;
	CExpression *pexprRight = nullptr;
	CExpression *pexprJoin = nullptr;
	BuildInnerJoinEqui(fix, &pexprLeft, &pexprRight, &pexprJoin);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);

	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		// <a0> left key (1 col), <a1> right key (1 col), t0/t1 bound, predicate
		// recorded on the model.
		CDSLSymbolArray *pdrgpsym = prule->PfragSrc()->PopRoot()->Pdrgpsym();
		const CDSLSymbol *psymLeft = (*pdrgpsym)[0];
		const CDSLSymbol *psymRight = (*pdrgpsym)[1];
		CColRefArray *pdrgpcrL = pmodel->PdrgpcrAttrs(psymLeft);
		CColRefArray *pdrgpcrR = pmodel->PdrgpcrAttrs(psymRight);
		if (nullptr == pdrgpcrL || 1 != pdrgpcrL->Size() ||
			nullptr == pdrgpcrR || 1 != pdrgpcrR->Size() ||
			nullptr == pmodel->PexprJoinPred(psymLeft, psymRight))
		{
			eres = GPOS_FAILED;
		}
	}

	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLJoinTest::EresUnittest_InstantiatePreservesJoin
//---------------------------------------------------------------------------
static GPOS_RESULT
EresKeyedJoinRoundTrip(const CHAR *rule, BOOL leftJoin, BOOL residual)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, rule);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *leftCols = nullptr;
	CColRefArray *rightCols = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("keyed_left", 2, &leftCols);
	CExpression *pexprRight = fix.PexprLogicalGet("keyed_right", 2, &rightCols);
	CExpressionArray *conjuncts = GPOS_NEW(mp) CExpressionArray(mp);
	conjuncts->Append(fix.PexprEqPred((*leftCols)[0], (*rightCols)[0]));
	if (residual)
		conjuncts->Append(fix.PexprPredAtom((*leftCols)[1]));
	CExpression *predicate = CPredicateUtils::PexprConjunction(mp, conjuncts);
	CExpression *pexprJoin = leftJoin
		? fix.PexprLogicalLeftOuterJoin(pexprLeft, pexprRight, predicate)
		: fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, predicate);
	predicate->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CExpression *pexprTgt = nullptr;

	GPOS_RESULT eres = GPOS_OK;
	const BOOL matched = matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel);
	if (matched == residual)
	{
		eres = GPOS_FAILED;
	}
	else if (matched)
	{
		CDSLInstantiator inst(mp);
		pexprTgt = inst.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTgt ||
			pexprJoin->Pop()->Eopid() != pexprTgt->Pop()->Eopid() ||
			!(*pexprTgt)[2]->Matches((*pexprJoin)[2]))
		{
			eres = GPOS_FAILED;
		}
		else if (!pexprJoin->DeriveOutputColumns()->Equals(
					 pexprTgt->DeriveOutputColumns()))
		{
			// output-column invariant
			eres = GPOS_FAILED;
		}
		else if ((*pexprTgt)[0] != pexprLeft || (*pexprTgt)[1] != pexprRight)
		{
			// both relational children are the grafted subtrees (pointer identity)
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTgt);
	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_InstantiatePreservesJoin()
{
	const CHAR *rules[] = {
		GPOPT_DSL_JOIN_IDENTITY_RULE,
		"InnerJoin<a0 a1>(Input<t0>,Input<t1>)|"
		"InnerJoin<a2 a3>(Input<t4>,Input<t5>)|"
		"t4 := t0;t5 := t1;a2 := a0;a3 := a1",
		"LeftJoin<a0 a1>(Input<t0>,Input<t1>)|"
		"LeftJoin<a2 a3>(Input<t4>,Input<t5>)|"
		"TableEq(t4,t0);TableEq(t5,t1);AttrsEq(a2,a0);AttrsEq(a3,a1)",
		"LeftJoin<a0 a1>(Input<t0>,Input<t1>)|"
		"LeftJoin<a2 a3>(Input<t4>,Input<t5>)|"
		"t4 := t0;t5 := t1;a2 := a0;a3 := a1",
		"InnerJoin<a0 a1 a4 s0>(Input<t0>,Input<t1>)|"
		"InnerJoin<a2 a3 a5 s1>(Input<t4>,Input<t5>)|"
		"TableEq(t4,t0);TableEq(t5,t1);AttrsEq(a2,a0);AttrsEq(a3,a1);AttrsEq(a5,a4);SchemaEq(s1,s0)",
		"InnerJoin<a0 a1 a4 s0>(Input<t0>,Input<t1>)|"
		"InnerJoin<a2 a3 a5 s1>(Input<t4>,Input<t5>)|"
		"t4 := t0;t5 := t1;a2 := a0;a3 := a1;a5 := a4;s1 := s0",
		"LeftJoin<a0 a1 a4 s0>(Input<t0>,Input<t1>)|"
		"LeftJoin<a2 a3 a5 s1>(Input<t4>,Input<t5>)|"
		"TableEq(t4,t0);TableEq(t5,t1);AttrsEq(a2,a0);AttrsEq(a3,a1);AttrsEq(a5,a4);SchemaEq(s1,s0)",
		"LeftJoin<a0 a1 a4 s0>(Input<t0>,Input<t1>)|"
		"LeftJoin<a2 a3 a5 s1>(Input<t4>,Input<t5>)|"
		"t4 := t0;t5 := t1;a2 := a0;a3 := a1;a5 := a4;s1 := s0"
	};
	// Equality-only forms preserve exact key comparisons but reject unnamed
	// residuals, for both legacy aliases and expression bindings.
	for (ULONG i = 0; i < GPOS_ARRAY_SIZE(rules); i++)
		for (ULONG residual = 0; residual < 2; residual++)
			if (GPOS_OK != EresKeyedJoinRoundTrip(rules[i], i % 4 >= 2, residual))
				return GPOS_FAILED;
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_FullJoinRoundTrip()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_FULL_JOIN_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("t0", 2, &pdrgpcrLeft);
	CExpression *pexprRight = fix.PexprLogicalGet("t1", 2, &pdrgpcrRight);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	pexprLeft->AddRef();
	pexprRight->AddRef();
	pexprPred->AddRef();
	CExpression *pexprJoin = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalFullOuterJoin(mp), pexprLeft, pexprRight,
		pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CExpression *pexprTgt = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLInstantiator inst(mp);
		pexprTgt = inst.PexprInstantiate(prule, pmodel);
		if (nullptr == pexprTgt ||
			COperator::EopLogicalFullOuterJoin != pexprTgt->Pop()->Eopid() ||
			!pexprJoin->DeriveOutputColumns()->Equals(
				pexprTgt->DeriveOutputColumns()))
		{
			eres = GPOS_FAILED;
		}
	}

	CRefCount::SafeRelease(pexprTgt);
	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

static GPOS_RESULT
EresFullJoinExpansion(BOOL bindings)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	std::string text = GPOPT_DSL_FULL_JOIN_EXPANSION_RULE;
	if (bindings)
	{
		text.replace(text.find("ExprNulls(e0,a10,a12)"), strlen("ExprNulls(e0,a10,a12)"),
			"e0 := ExprNulls(a10);OutputAttrs(a12,e0)");
		text.replace(text.find("AttrsEq(a3,a2)"), strlen("AttrsEq(a3,a2)"), "a3 := a2");
	}
	CDSLRule *prule = PdslruleParseLocal(mp, text.c_str());
	CExpression *pexprLeft = CUtils::PexprLogicalCTGDummy(mp);
	CExpression *pexprRight = CUtils::PexprLogicalCTGDummy(mp);
	CExpression *pexprPred = CUtils::PexprScalarConstBool(mp, true);
	pexprLeft->AddRef();
	pexprRight->AddRef();
	CExpression *pexprJoin = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalFullOuterJoin(mp), pexprLeft, pexprRight,
		pexprPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	ULONG failed = gpos::ulong_max;
	const BOOL matched = nullptr != prule && matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel);
	const BOOL checked = matched && checker.FCheck(prule, pmodel, nullptr, &failed);
	if (checked)
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		CExpression *pexprAnchorB = nullptr == pexprTarget
			? nullptr
			: (*pexprTarget)[0];
		CExpression *pexprUnion = nullptr == pexprAnchorB
			? nullptr
			: (*pexprAnchorB)[0];
		if (nullptr != pexprUnion &&
			COperator::EopLogicalCTEAnchor == pexprTarget->Pop()->Eopid() &&
			COperator::EopLogicalCTEAnchor == pexprAnchorB->Pop()->Eopid() &&
			COperator::EopLogicalUnionAll == pexprUnion->Pop()->Eopid() &&
			COperator::EopLogicalLeftOuterJoin ==
				(*pexprUnion)[0]->Pop()->Eopid() &&
			COperator::EopLogicalProject == (*pexprUnion)[1]->Pop()->Eopid())
		{
			CExpression *pexprLeftJoin = (*pexprUnion)[0];
			CExpression *pexprAntiJoin = (*(*pexprUnion)[1])[0];
			const ULONG idA =
				CLogicalCTEAnchor::PopConvert(pexprTarget->Pop())->Id();
			const ULONG idB =
				CLogicalCTEAnchor::PopConvert(pexprAnchorB->Pop())->Id();
			CCTEInfo *ctes = COptCtxt::PoctxtFromTLS()->Pcteinfo();
			GPOS_UNITTEST_ASSERT(ctes->FUsed(idA) && ctes->FUsed(idB));
			GPOS_UNITTEST_ASSERT(ctes->UlConsumers(idA) == 2 && ctes->UlConsumers(idB) == 2);
			CLogicalSetOp *popUnion =
				CLogicalSetOp::PopConvert(pexprUnion->Pop());
			CColRefArray *pdrgpcrOutput = popUnion->PdrgpcrOutput();
			CColRefArray *pdrgpcrLeft =
				pexprLeft->DeriveOutputColumns()->Pdrgpcr(mp);
			CColRefArray *pdrgpcrRight =
				pexprRight->DeriveOutputColumns()->Pdrgpcr(mp);
			eres = COperator::EopLogicalLeftAntiSemiJoin ==
						pexprAntiJoin->Pop()->Eopid() &&
				idA == CLogicalCTEConsumer::PopConvert(
						   (*pexprLeftJoin)[0]->Pop())->UlCTEId() &&
				idB == CLogicalCTEConsumer::PopConvert(
						   (*pexprLeftJoin)[1]->Pop())->UlCTEId() &&
				idB == CLogicalCTEConsumer::PopConvert(
						   (*pexprAntiJoin)[0]->Pop())->UlCTEId() &&
				idA == CLogicalCTEConsumer::PopConvert(
						   (*pexprAntiJoin)[1]->Pop())->UlCTEId() &&
				pdrgpcrOutput->Size() ==
					pdrgpcrLeft->Size() + pdrgpcrRight->Size() &&
				(*pdrgpcrOutput)[0] == (*pdrgpcrLeft)[0] &&
				(*pdrgpcrOutput)[pdrgpcrLeft->Size()] == (*pdrgpcrRight)[0]
				? GPOS_OK
				: GPOS_FAILED;
			pdrgpcrLeft->Release();
			pdrgpcrRight->Release();
		}
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprJoin->Release();
	pexprLeft->Release();
	pexprRight->Release();
	CRefCount::SafeRelease(prule);
	if (GPOS_OK != eres)
	{
		GPOS_TRACE_FORMAT("FullJoin expansion bindings=%d matched=%d checked=%d constraint=%lu target=%d",
			bindings, matched, checked, failed, nullptr != pexprTarget);
	}
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_FullJoinExpansion()
{
	return GPOS_OK == EresFullJoinExpansion(false)
		? EresFullJoinExpansion(true) : GPOS_FAILED;
}

static GPOS_RESULT
EresLeftJoinExpansion(BOOL bindings)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	std::string text = GPOPT_DSL_LEFT_JOIN_EXPANSION_RULE;
	if (bindings)
	{
		text.replace(text.find("ExprNulls(e0,a11,a12)"), strlen("ExprNulls(e0,a11,a12)"),
			"e0 := ExprNulls(a11);OutputAttrs(a12,e0)");
		text.replace(text.find("AttrsEq(a3,a2)"), strlen("AttrsEq(a3,a2)"), "a3 := a2");
	}
	CDSLRule *prule = PdslruleParseLocal(mp, text.c_str());
	CExpression *pexprLeft = CUtils::PexprLogicalCTGDummy(mp);
	CExpression *pexprRight = CUtils::PexprLogicalCTGDummy(mp);
	CExpression *pexprPred = CUtils::PexprScalarConstBool(mp, true);
	CExpression *pexprJoin =
		fix.PexprLogicalLeftOuterJoin(pexprLeft, pexprRight, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLConstraintChecker checker(mp);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_FAILED;
	if (nullptr != prule &&
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel) &&
		checker.FCheck(prule, pmodel))
	{
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		CExpression *pexprAnchorB = nullptr == pexprTarget
			? nullptr
			: (*pexprTarget)[0];
		CExpression *pexprUnion = nullptr == pexprAnchorB
			? nullptr
			: (*pexprAnchorB)[0];
		if (nullptr != pexprUnion &&
			COperator::EopLogicalCTEAnchor == pexprTarget->Pop()->Eopid() &&
			COperator::EopLogicalCTEAnchor == pexprAnchorB->Pop()->Eopid() &&
			COperator::EopLogicalUnionAll == pexprUnion->Pop()->Eopid() &&
			COperator::EopLogicalInnerJoin == (*pexprUnion)[0]->Pop()->Eopid() &&
			COperator::EopLogicalProject == (*pexprUnion)[1]->Pop()->Eopid())
		{
			CExpression *pexprInnerJoin = (*pexprUnion)[0];
			CExpression *pexprAntiJoin = (*(*pexprUnion)[1])[0];
			const ULONG idA =
				CLogicalCTEAnchor::PopConvert(pexprTarget->Pop())->Id();
			const ULONG idB =
				CLogicalCTEAnchor::PopConvert(pexprAnchorB->Pop())->Id();
			CLogicalSetOp *popUnion =
				CLogicalSetOp::PopConvert(pexprUnion->Pop());
			CColRefArray *pdrgpcrOutput = popUnion->PdrgpcrOutput();
			CColRefArray *pdrgpcrLeft =
				pexprLeft->DeriveOutputColumns()->Pdrgpcr(mp);
			CColRefArray *pdrgpcrRight =
				pexprRight->DeriveOutputColumns()->Pdrgpcr(mp);
			eres = COperator::EopLogicalLeftAntiSemiJoin ==
						pexprAntiJoin->Pop()->Eopid() &&
				idA == CLogicalCTEConsumer::PopConvert(
						   (*pexprInnerJoin)[0]->Pop())->UlCTEId() &&
				idB == CLogicalCTEConsumer::PopConvert(
						   (*pexprInnerJoin)[1]->Pop())->UlCTEId() &&
				idA == CLogicalCTEConsumer::PopConvert(
						   (*pexprAntiJoin)[0]->Pop())->UlCTEId() &&
				idB == CLogicalCTEConsumer::PopConvert(
						   (*pexprAntiJoin)[1]->Pop())->UlCTEId() &&
				pdrgpcrOutput->Size() ==
					pdrgpcrLeft->Size() + pdrgpcrRight->Size() &&
				(*pdrgpcrOutput)[0] == (*pdrgpcrLeft)[0] &&
				(*pdrgpcrOutput)[pdrgpcrLeft->Size()] == (*pdrgpcrRight)[0]
				? GPOS_OK
				: GPOS_FAILED;
			pdrgpcrLeft->Release();
			pdrgpcrRight->Release();
		}
	}

	// The second input is correlated. Reject both shares before allocating either producer ID.
	if (GPOS_OK == eres)
	{
		CAutoRef<CExpression> parameter(fix.PexprPredAtom(fix.PcrCreateInt4("outer_parameter")));
		CAutoRef<CExpression> inner(fix.PexprLogicalSelect(pexprRight, parameter.Value()));
		CAutoRef<CExpression> correlated(fix.PexprLogicalLeftOuterJoin(pexprLeft, inner.Value(), (*pexprJoin)[2]));
		CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
		GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), correlated.Value(), model.Value()));
		GPOS_UNITTEST_ASSERT(checker.FCheck(prule, model.Value()));
		CCTEInfo *ctes = COptCtxt::PoctxtFromTLS()->Pcteinfo();
		const ULONG before = ctes->next_id();
		CDSLInstantiator instantiator(mp);
		CAutoRef<CExpression> target(instantiator.PexprInstantiate(prule, model.Value()));
		GPOS_UNITTEST_ASSERT(nullptr == target.Value() && before + 1 == ctes->next_id());
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprJoin->Release();
	pexprLeft->Release();
	pexprRight->Release();
	CRefCount::SafeRelease(prule);
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_LeftJoinExpansion()
{
	return GPOS_OK == EresLeftJoinExpansion(false)
		? EresLeftJoinExpansion(true) : GPOS_FAILED;
}

static GPOS_RESULT
EresKeyedOutputCommute(const CHAR *rule)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, rule);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CExpression *pexprLeft = nullptr;
	CExpression *pexprRight = nullptr;
	CExpression *pexprJoin = nullptr;
	BuildInnerJoinEqui(fix, &pexprLeft, &pexprRight, &pexprJoin);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	CExpression *pexprTarget = nullptr;
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		CDSLSymbolArray *pdrgpsym =
			prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CColRefArray *pdrgpcrOutput =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
		CColRefArray *pdrgpcrSchema =
			pmodel->PdrgpcrSchema((*pdrgpsym)[3]);
		CDSLInstantiator instantiator(mp);
		pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		GPOS_UNITTEST_ASSERT(nullptr != pdrgpcrOutput);
		GPOS_UNITTEST_ASSERT(nullptr != pdrgpcrSchema);
		GPOS_UNITTEST_ASSERT(
			CColRef::Equals(pdrgpcrOutput, pdrgpcrSchema));
		GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
		GPOS_UNITTEST_ASSERT((*pexprTarget)[0] == pexprRight);
		GPOS_UNITTEST_ASSERT((*pexprTarget)[1] == pexprLeft);
		GPOS_UNITTEST_ASSERT(pexprTarget->DeriveOutputColumns()->Equals(
			pexprJoin->DeriveOutputColumns()));
	}

	CRefCount::SafeRelease(pexprTarget);
	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_ExtendedOutputPreservesCommutedJoin()
{
	const CHAR *rules[] = {
		GPOPT_DSL_JOIN_OUTPUT_COMMUTE_RULE,
		"InnerJoin<a0 a1 a2 s0>(Input<t0>,Input<t1>)|"
		"InnerJoin<a3 a4 a5 s1>(Input<t2>,Input<t3>)|"
		"t2 := t1;t3 := t0;a3 := a1;a4 := a0;a5 := a2;s1 := s0"
	};
	for (const CHAR *rule : rules)
		if (GPOS_OK != EresKeyedOutputCommute(rule))
			return GPOS_FAILED;
	return GPOS_OK;
}

static GPOS_RESULT
EresNestedKeyedJoin(const CHAR *rule)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(mp, rule);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CColRefArray *pdrgpcr0 = nullptr;
	CColRefArray *pdrgpcr1 = nullptr;
	CColRefArray *pdrgpcr2 = nullptr;
	CExpression *pexpr0 = fix.PexprLogicalGet("nested_t0", 2, &pdrgpcr0);
	CExpression *pexpr1 = fix.PexprLogicalGet("nested_t1", 2, &pdrgpcr1);
	CExpression *pexpr2 = fix.PexprLogicalGet("nested_t2", 2, &pdrgpcr2);
	CExpression *pexprInnerPred =
		fix.PexprEqPred((*pdrgpcr0)[0], (*pdrgpcr1)[0]);
	CExpression *pexprInner =
		fix.PexprLogicalInnerJoin(pexpr0, pexpr1, pexprInnerPred);
	CExpression *pexprOuterPred =
		fix.PexprEqPred((*pdrgpcr0)[1], (*pdrgpcr2)[1]);
	CExpression *pexprSource =
		fix.PexprLogicalInnerJoin(pexprInner, pexpr2, pexprOuterPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalInnerJoin ==
				(*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT((*pexprTarget)[2]->Matches(pexprOuterPred));
	GPOS_UNITTEST_ASSERT((*(*pexprTarget)[0])[2]->Matches(pexprInnerPred));
	GPOS_UNITTEST_ASSERT(!pexprOuterPred->Matches(pexprInnerPred));

	pexprTarget->Release();
	pmodel->Release();
	pexprSource->Release();
	pexprOuterPred->Release();
	pexprInner->Release();
	pexprInnerPred->Release();
	pexpr0->Release();
	pexpr1->Release();
	pexpr2->Release();
	prule->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLJoinTest::EresUnittest_NestedJoinPredicatesStayLocal()
{
	const CHAR *rules[] = {
		GPOPT_DSL_NESTED_JOIN_IDENTITY_RULE,
		"InnerJoin<a0 a1>(InnerJoin<a2 a3>(Input<t0>,Input<t1>),Input<t2>)|"
		"InnerJoin<a4 a5>(InnerJoin<a6 a7>(Input<t3>,Input<t4>),Input<t5>)|"
		"t3 := t0;t4 := t1;t5 := t2;a4 := a0;a5 := a1;a6 := a2;a7 := a3"
	};
	for (const CHAR *rule : rules)
		if (GPOS_OK != EresNestedKeyedJoin(rule))
			return GPOS_FAILED;
	return GPOS_OK;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLJoinTest::EresUnittest_NonEquiPredicateResidual
//
//	@doc:
//		Join predicate = (t0.c0 = t1.c0) AND IsNull(t0.c1). The equi conjunct binds
//		as a key; the non-equi atom is preserved as residual; instantiation still
//		produces a join whose output columns match the source.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLJoinTest::EresUnittest_NonEquiPredicateResidual()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule =
		PdslruleParseLocal(mp, GPOPT_DSL_JOIN_RESIDUAL_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("t0", 2, &pdrgpcrLeft);
	CExpression *pexprRight = fix.PexprLogicalGet("t1", 2, &pdrgpcrRight);

	// (t0.c0 = t1.c0) AND IsNull(t0.c1)
	CExpression *pexprEq =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprAtom = fix.PexprPredAtom((*pdrgpcrLeft)[1]);
	CExpressionArray *pdrgpexpr = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexpr->Append(pexprEq);
	pdrgpexpr->Append(pexprAtom);
	CExpression *pexprPred = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd),
		pdrgpexpr);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CExpression *pexprTgt = nullptr;

	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		// One equi key each side; the residual expression and its dependencies
		// are first-class bindings rather than an unstructured leftover.
		CDSLSymbolArray *pdrgpsym = prule->PfragSrc()->PopRoot()->Pdrgpsym();
		CColRefArray *pdrgpcrL = pmodel->PdrgpcrAttrs((*pdrgpsym)[0]);
		CExpression *pexprResidual = pmodel->PexprPred((*pdrgpsym)[2]);
		CColRefArray *pdrgpcrResidualL =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[3]);
		CColRefArray *pdrgpcrResidualR =
			pmodel->PdrgpcrAttrs((*pdrgpsym)[4]);
		if (nullptr == pdrgpcrL || 1 != pdrgpcrL->Size() ||
			nullptr == pexprResidual ||
			nullptr == pdrgpcrResidualL || 1 != pdrgpcrResidualL->Size() ||
			nullptr == pdrgpcrResidualR || 0 != pdrgpcrResidualR->Size() ||
			!pexprResidual->Matches(pexprAtom))
		{
			eres = GPOS_FAILED;
		}
		else
		{
			CDSLInstantiator inst(mp);
			pexprTgt = inst.PexprInstantiate(prule, pmodel);
			if (nullptr == pexprTgt ||
				!(*pexprTgt)[2]->Matches((*pexprJoin)[2]) ||
				!pexprJoin->DeriveOutputColumns()->Equals(
					pexprTgt->DeriveOutputColumns()))
			{
				eres = GPOS_FAILED;
			}
		}
	}

	CRefCount::SafeRelease(pexprTgt);
	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLJoinTest::EresUnittest_NoFireOnWrongRoot
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLJoinTest::EresUnittest_NoFireOnWrongRoot()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_JOIN_IDENTITY_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 2, &pdrgpcrOut);
	CExpression *pexprPred = fix.PexprPredAtom((*pdrgpcrOut)[0]);
	CExpression *pexprSelect = fix.PexprLogicalSelect(pexprGet, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);

	// a join-rooted rule must NOT match a Select.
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

//---------------------------------------------------------------------------
//	@function:
//		CDSLJoinTest::EresUnittest_ReferenceRejectsWithoutFK
//
//	@doc:
//		The match binds fine, but FCheckConstraints must REJECT because the
//		programmatic fixture carries no FK metadata (FCheckReference cannot confirm
//		the FK). Live FK verification is a base-C concern (doc M2 §C).
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLJoinTest::EresUnittest_ReferenceRejectsWithoutFK()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_JOIN_REFERENCE_RULE);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CExpression *pexprLeft = nullptr;
	CExpression *pexprRight = nullptr;
	CExpression *pexprJoin = nullptr;
	BuildInnerJoinEqui(fix, &pexprLeft, &pexprRight, &pexprJoin);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLConstraintChecker checker(mp);

	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel))
	{
		// the structural match should still succeed
		eres = GPOS_FAILED;
	}
	else if (checker.FCheck(prule, pmodel))
	{
		// but the Reference constraint must gate the fire (no FK => reject)
		eres = GPOS_FAILED;
	}

	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLJoinTest::EresUnittest_ReferenceAcceptsReflexiveBaseColumn
//
//	@doc:
//		Two aliases of one base relation satisfy Reference(t0,a0,t1,a1) when
//		the bound attribute vectors name the same column.  No FK metadata is
//		needed: inclusion of a relation's column in itself is reflexive.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLJoinTest::EresUnittest_ReferenceAcceptsReflexiveBaseColumn()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_JOIN_REFERENCE_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CTableDescriptor *ptabdesc =
		fix.PtabdescCreate("self_reference", 2, gpos::ulong_max, false);
	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet(ptabdesc, "self_reference_left", &pdrgpcrLeft);
	ptabdesc->AddRef();
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight =
		fix.PexprLogicalGet(ptabdesc, "self_reference_right", &pdrgpcrRight);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres =
		matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel) &&
				checker.FCheck(prule, pmodel)
			? GPOS_OK
			: GPOS_FAILED;

	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLJoinTest::EresUnittest_ReferenceRejectsFilteredReflexiveTarget
//
//	@doc:
//		The reflexive shortcut must not treat a filtered alias as the complete
//		referred relation: the filter may have removed a value from the inclusion
//		dependency's target domain.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLJoinTest::EresUnittest_ReferenceRejectsFilteredReflexiveTarget()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(mp, GPOPT_DSL_JOIN_REFERENCE_RULE);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CTableDescriptor *ptabdesc =
		fix.PtabdescCreate("filtered_self_reference", 2, gpos::ulong_max, false);
	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet(
		ptabdesc, "filtered_self_reference_left", &pdrgpcrLeft);
	ptabdesc->AddRef();
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRightGet = fix.PexprLogicalGet(
		ptabdesc, "filtered_self_reference_right", &pdrgpcrRight);
	CExpression *pexprFilterPred = fix.PexprPredAtom((*pdrgpcrRight)[1]);
	CExpression *pexprRight =
		fix.PexprLogicalSelect(pexprRightGet, pexprFilterPred);
	pexprRightGet->Release();
	pexprFilterPred->Release();
	CExpression *pexprJoinPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprJoinPred);
	pexprJoinPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprJoin, pmodel) ||
		checker.FCheck(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}

	pmodel->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

// EOF
