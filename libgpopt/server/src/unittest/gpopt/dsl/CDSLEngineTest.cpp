//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLEngineTest.cpp
//
//	@doc:
//		Shell registration, dispatch, and engine admission tests.
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLEngineTest.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

#include "gpos/base.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/task/CAutoTraceFlag.h"
#include "gpos/test/CUnittest.h"

#include "naucrates/traceflags/traceflags.h"
#include "gpopt/base/CDrvdPropRelational.h"
#include "gpopt/base/CDrvdPropScalar.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/dsl/CDSLRuleLoader.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/dsl/CDSLRulePrefixIndex.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGbAggDeduplicate.h"
#include "gpopt/operators/CLogicalInnerApply.h"
#include "gpopt/operators/CLogicalInnerCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalLeftSemiCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftOuterApply.h"
#include "gpopt/operators/CLogicalLeftOuterCorrelatedApply.h"
#include "gpopt/operators/CLogicalInnerJoin.h"
#include "gpopt/operators/CLogicalLeftOuterJoin.h"
#include "gpopt/operators/CLogicalFullOuterJoin.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CLogicalUnion.h"
#include "gpopt/operators/CLogicalUnionAll.h"
#include "gpopt/operators/CPatternNode.h"
#include "gpopt/operators/CPatternTree.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/search/CGroup.h"
#include "gpopt/search/CGroupExpression.h"
#include "gpopt/search/CGroupProxy.h"
#include "gpopt/search/CJobJoinEnumeration.h"
#include "gpopt/xforms/CXform.h"
#include "gpopt/xforms/CXformDSLRule_Select.h"
#include "gpopt/xforms/CXformFactory.h"

using namespace gpopt;

//---------------------------------------------------------------------------
//	@function:
//		CDSLEngineTest::EresUnittest
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLEngineTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_ShellRegistered),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_SelectDispatches),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_UnionShellsDispatch),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_LimitShellDispatch),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_Bucketing),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_PrefixIndex),
		GPOS_UNITTEST_FUNC(
			CDSLEngineTest::EresUnittest_SubqueryRepresentationCapability),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_CapabilityMetadata),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_DSLProvenance),
		GPOS_UNITTEST_FUNC(
			CDSLEngineTest::EresUnittest_DPHyperNativeOwnership),
		GPOS_UNITTEST_FUNC(
			CDSLEngineTest::EresUnittest_ReachableTransientEmptyGroup),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_UnorderedMemoHash),
		GPOS_UNITTEST_FUNC(CDSLEngineTest::EresUnittest_EmptyModel),
	};

	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLEngineTest::EresUnittest_DPHyperNativeOwnership()
{
	if (!CXform::FDSLShell(CXform::ExfDSLRuleLimit) ||
		!CXform::FDSLShell(CXform::ExfDSLRuleWindow) ||
		CXform::FDSLShell(CXform::ExfDPHyperJoinRegion) ||
		!CXform::FPGORCAExploration(CXform::ExfDPHyperJoinRegion) ||
		CXform::FPGORCAExploration(CXform::ExfSimplifyGbAgg))
	{
		return GPOS_FAILED;
	}
	CXformFactory *factory = CXformFactory::Pxff();
	if (nullptr == factory)
	{
		return GPOS_FAILED;
	}

	ULONG join_enumeration = 0;
	ULONG owned = 0;
	for (ULONG ul = 0; ul < CXform::ExfDSLRuleSelect; ul++)
	{
		const CXform::EXformId exfid = static_cast<CXform::EXformId>(ul);
		if (!CJobJoinEnumeration::FNativeJoinEnumerationXform(exfid))
		{
			continue;
		}
		if (!factory->IsXformIdUsed(exfid) ||
			!factory->Pxf(exfid)->FExploration())
		{
			return GPOS_FAILED;
		}
		join_enumeration++;
		owned += CJobJoinEnumeration::FReplacesNativeXform(exfid) ? 1 : 0;
	}

	return 19 == join_enumeration && 19 == owned &&
			!CJobJoinEnumeration::FReplacesNativeXform(
				CXform::ExfSimplifyGbAgg) &&
			!CJobJoinEnumeration::FReplacesNativeXform(
				CXform::ExfImplementFullOuterMergeJoin)
		? GPOS_OK
		: GPOS_FAILED;
}

namespace
{
CExpression *
PexprPrefixLeaf(CMemoryPool *mp)
{
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternTree(mp));
}

CExpression *
PexprPrefixJoin(CMemoryPool *mp, CExpression *pexprLeft,
				CExpression *pexprRight)
{
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalInnerJoin(mp), pexprLeft, pexprRight,
		PexprPrefixLeaf(mp));
}

CExpression *
PexprPrefixGbAgg(CMemoryPool *mp, COperator::EGbAggType egbaggtype,
				 CExpression *pexprRel)
{
	return GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp)
			CLogicalGbAgg(mp, GPOS_NEW(mp) CColRefArray(mp), egbaggtype),
		pexprRel,
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarProjectList(mp)));
}

CExpression *
PexprPrefixGbAggDeduplicate(CMemoryPool *mp, CExpression *pexprRel)
{
	return GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CLogicalGbAggDeduplicate(
			mp, GPOS_NEW(mp) CColRefArray(mp),
			COperator::EgbaggtypeGlobal, GPOS_NEW(mp) CColRefArray(mp)),
		pexprRel, PexprPrefixLeaf(mp));
}

CDSLRule *
PrulePrefix(CMemoryPool *mp, const CHAR *szRule)
{
	return CDSLRuleParser::PdslruleParse(mp, szRule, "EQ", nullptr);
}
}  // namespace

GPOS_RESULT
CDSLEngineTest::EresUnittest_PrefixIndex()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	CDSLRule *pruleAny = PrulePrefix(
		mp,
		"InnerJoin<a0 a1>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *pruleLeft = PrulePrefix(
		mp,
		"InnerJoin<a0 a1>(InnerJoin<a2 a3>(Input<t0>,Input<t1>),Input<t2>)|"
		"Input<t3>|TableEq(t3,t0)");
	CDSLRule *pruleRight = PrulePrefix(
		mp,
		"InnerJoin<a0 a1>(Input<t0>,InnerJoin<a2 a3>(Input<t1>,Input<t2>))|"
		"Input<t3>|TableEq(t3,t0)");
	CDSLRule *pruleFallback = PrulePrefix(
		mp,
		"Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr == pruleAny || nullptr == pruleLeft ||
		nullptr == pruleRight || nullptr == pruleFallback)
	{
		CRefCount::SafeRelease(pruleAny);
		CRefCount::SafeRelease(pruleLeft);
		CRefCount::SafeRelease(pruleRight);
		CRefCount::SafeRelease(pruleFallback);
		return GPOS_FAILED;
	}

	CDSLRulePrefixIndex *pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	// Deliberately insert out of order: returned candidates must follow ordinal.
	pindex->Insert(pruleRight, 2, COperator::EopLogicalInnerJoin);
	pindex->Insert(pruleFallback, 3, COperator::EopLogicalInnerJoin);
	pindex->Insert(pruleAny, 0, COperator::EopLogicalInnerJoin);
	pindex->Insert(pruleLeft, 1, COperator::EopLogicalInnerJoin);

	CExpression *pexpr = PexprPrefixJoin(
		mp,
		PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)),
		PexprPrefixLeaf(mp));
	CDSLRuleArray *pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	BOOL fValid =
		1 == pindex->UlFallbackRules() && 3 == pdrgprule->Size() &&
		pruleAny == (*pdrgprule)[0] && pruleLeft == (*pdrgprule)[1] &&
		pruleFallback == (*pdrgprule)[2];

	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	CDSLRulePrefixIndex fallbackOnly(mp);
	fallbackOnly.Insert(pruleFallback, 0, COperator::EopLogicalInnerJoin);
	pruleFallback->Release();
	pruleRight->Release();
	pruleLeft->Release();
	pruleAny->Release();

	// Filter chains normalize to one Select. The trie indexes the stable Select
	// prefix and then distinguishes the exposed base relation. An Input base is
	// still the general wildcard candidate.
	CDSLRule *pruleFilterLeft = PrulePrefix(
		mp,
		"Filter<p0 a2>(LeftJoin<a0 a1>(Input<t0>,Input<t1>))|Input<t2>|"
		"TableEq(t2,t0)");
	CDSLRule *pruleFilterInner = PrulePrefix(
		mp,
		"Filter<p0 a2>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|Input<t2>|"
		"TableEq(t2,t0)");
	CDSLRule *pruleFilterAny = PrulePrefix(
		mp,
		"Filter<p1 a1>(Filter<p0 a0>(Input<t0>))|Input<t1>|"
		"TableEq(t1,t0)");
	if (nullptr == pruleFilterLeft || nullptr == pruleFilterInner ||
		nullptr == pruleFilterAny)
	{
		CRefCount::SafeRelease(pruleFilterLeft);
		CRefCount::SafeRelease(pruleFilterInner);
		CRefCount::SafeRelease(pruleFilterAny);
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleFilterLeft, 0, COperator::EopLogicalSelect);
	pindex->Insert(pruleFilterInner, 1, COperator::EopLogicalSelect);
	pindex->Insert(pruleFilterAny, 2, COperator::EopLogicalSelect);
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp),
		PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)),
		PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 2 == pdrgprule->Size() &&
			 pruleFilterInner == (*pdrgprule)[0] &&
			 pruleFilterAny == (*pdrgprule)[1];
	pdrgprule->Release();
	pexpr->Release();
	// NULL-rejection rules match the outer kind explicitly; InnerJoin never
	// becomes a candidate merely because a Select surrounds an outer join.
	for (BOOL full : {false, true})
	{
		COperator *op = full
			? static_cast<COperator *>(GPOS_NEW(mp) CLogicalFullOuterJoin(mp))
			: static_cast<COperator *>(GPOS_NEW(mp) CLogicalLeftOuterJoin(mp));
		pexpr = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			GPOS_NEW(mp) CExpression(mp, op, PexprPrefixLeaf(mp),
				PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)), PexprPrefixLeaf(mp));
		pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
		fValid = fValid && (full ? 1UL : 2UL) == pdrgprule->Size() &&
			(full ? pruleFilterAny : pruleFilterLeft) == (*pdrgprule)[0];
		if (!full)
			fValid = fValid && pruleFilterAny == (*pdrgprule)[1];
		pdrgprule->Release();
		pexpr->Release();
	}

	GPOS_DELETE(pindex);
	pruleFilterAny->Release();
	pruleFilterInner->Release();
	pruleFilterLeft->Release();

	// Target-only bindings keep a literal root Select, while nested Filters
	// and rules routed to another root must retain their conservative views.
	CDSLRule *directFilter = PrulePrefix(mp,
		"Filter<p0 a2>(InnerJoin<p1 a0 a1>(Input<t0>,Input<t1>))|"
		"Input<t2>|t2 := t0");
	CDSLRule *nestedFilter = PrulePrefix(mp,
		"Filter<p2 a3>(Filter<p0 a2>(InnerJoin<p1 a0 a1>(Input<t0>,Input<t1>)))|"
		"Input<t2>|t2 := t0");
	GPOS_UNITTEST_ASSERT(nullptr != directFilter && nullptr != nestedFilter);
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(directFilter, 0, COperator::EopLogicalSelect);
	pindex->Insert(nestedFilter, 1, COperator::EopLogicalSelect);
	for (BOOL joined : {false, true})
	{
		CExpression *input = joined
			? PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp))
			: PexprPrefixLeaf(mp);
		pexpr = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			input, PexprPrefixLeaf(mp));
		pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
		fValid = fValid && 0 == pindex->UlFallbackRules() &&
			(joined ? 2UL : 1UL) == pdrgprule->Size() &&
			(joined ? directFilter : nestedFilter) == (*pdrgprule)[0];
		pdrgprule->Release();
		pexpr->Release();
	}
	GPOS_DELETE(pindex);
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(directFilter, 0, COperator::EopLogicalInnerJoin);
	pexpr = PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 1 == pindex->UlFallbackRules() &&
		1 == pdrgprule->Size() && directFilter == (*pdrgprule)[0];
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	directFilter->Release();
	nestedFilter->Release();

	// Filter(LeftApply) is the production view of a value subquery under a
	// general boolean expression. Before Select2Apply, the live Select child is
	// still the original outer relation, so the index must retain the rule based
	// on the stable Select shell and leave the complete view to the matcher.
	CDSLRule *pruleFilterApply = PrulePrefix(
		mp,
		"Filter<p0 a0 a1>(LeftApply<p1 a2 a3 a4>(Input<t0>,Input<t1>))|"
		"Input<t2>|TableEq(t2,t0)");
	if (nullptr == pruleFilterApply)
	{
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleFilterApply, 0, COperator::EopLogicalSelect);
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), PexprPrefixLeaf(mp),
		PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 0 == pindex->UlFallbackRules() &&
		1 == pdrgprule->Size() && pruleFilterApply == (*pdrgprule)[0];
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	pruleFilterApply->Release();

	// Ordinary root Proj has a stable Project prefix even though its matcher may
	// peel representation shells below it. The direct child path remains fully
	// discriminated for the common case.
	CDSLRule *pruleProjLeft = PrulePrefix(
		mp,
		"Proj<a2 s0>(LeftJoin<a0 a1>(Input<t0>,Input<t1>))|Input<t2>|"
		"TableEq(t2,t0)");
	CDSLRule *pruleProjInner = PrulePrefix(
		mp,
		"Proj<a2 s0>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|Input<t2>|"
		"TableEq(t2,t0)");
	CDSLRule *pruleProjAny = PrulePrefix(
		mp,
		"Proj<a0 s0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr == pruleProjLeft || nullptr == pruleProjInner ||
		nullptr == pruleProjAny)
	{
		CRefCount::SafeRelease(pruleProjLeft);
		CRefCount::SafeRelease(pruleProjInner);
		CRefCount::SafeRelease(pruleProjAny);
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleProjLeft, 0, COperator::EopLogicalProject);
	pindex->Insert(pruleProjInner, 1, COperator::EopLogicalProject);
	pindex->Insert(pruleProjAny, 2, COperator::EopLogicalProject);
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp),
		PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)),
		PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 2 == pdrgprule->Size() &&
			 pruleProjInner == (*pdrgprule)[0] &&
			 pruleProjAny == (*pdrgprule)[1];
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	pruleProjAny->Release();
	pruleProjInner->Release();
	pruleProjLeft->Release();

	// Proj(Apply) may be presented before unnesting as Project(base,
	// ScalarSubquery). Its necessary trie prefix stops at Project, so the rule
	// remains a candidate even when the live relational child is not yet Apply.
	CDSLRule *pruleProjApply = PrulePrefix(
		mp,
		"Proj<a0 s0>(LeftApply<p0 a1 a2 a3>(Input<t0>,Input<t1>))|"
		"Input<t2>|TableEq(t2,t0)");
	CDSLRule *pruleNestedProjApply = PrulePrefix(
		mp,
		"Proj<a0 s0>(Proj<a1 s1>(LeftApply<p0 a2 a3 a4>(Input<t0>,"
		"Input<t1>)))|Input<t2>|TableEq(t2,t0)");
	if (nullptr == pruleProjApply || nullptr == pruleNestedProjApply)
	{
		CRefCount::SafeRelease(pruleProjApply);
		CRefCount::SafeRelease(pruleNestedProjApply);
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleProjApply, 0, COperator::EopLogicalProject);
	pindex->Insert(pruleNestedProjApply, 1, COperator::EopLogicalProject);
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), PexprPrefixLeaf(mp),
		PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 0 == pindex->UlFallbackRules() &&
		2 == pdrgprule->Size() && pruleProjApply == (*pdrgprule)[0] &&
		pruleNestedProjApply == (*pdrgprule)[1];
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	pruleNestedProjApply->Release();
	pruleProjApply->Release();

	// References preserve the Filter-on-Join view below Compute. Structural
	// predicates still require the literal Select; the trie must distinguish them.
	CDSLRule *reference = PrulePrefix(mp,
		"Compute<e0 a0 s0>(Filter<p0 a1>(Input<t0>))|Input<t1>|t1 := t0");
	CDSLRule *structural = PrulePrefix(mp,
		"Compute<e0 a0 s0>(Filter<Not(Not(p0)) a1>(Input<t0>))|"
		"Input<t1>|t1 := t0");
	if (nullptr == reference || nullptr == structural)
	{
		CRefCount::SafeRelease(reference);
		CRefCount::SafeRelease(structural);
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(reference, 0, COperator::EopLogicalProject);
	pindex->Insert(structural, 1, COperator::EopLogicalProject);
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp),
		PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)),
		PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 0 == pindex->UlFallbackRules() &&
		1 == pdrgprule->Size() && reference == (*pdrgprule)[0];
	pdrgprule->Release();
	pexpr->Release();
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)), PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 2 == pdrgprule->Size();
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	structural->Release();
	reference->Release();

	// Exact Apply prefixes accept their correlated runtime carrier.
	CDSLRule *pruleComputeApply = PrulePrefix(
		mp,
		"Compute<e0 a0 s0>(Compute<e1 a1 s1>(LeftApply<p0 a2 a3 a4>("
		"Input<t0>,Input<t1>)))|Input<t2>|TableEq(t2,t0)");
	if (nullptr == pruleComputeApply)
	{
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleComputeApply, 0, COperator::EopLogicalProject);
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp),
		GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CLogicalProject(mp),
			GPOS_NEW(mp) CExpression(
				mp, GPOS_NEW(mp) CLogicalLeftOuterCorrelatedApply(mp),
				PexprPrefixLeaf(mp), PexprPrefixLeaf(mp),
				PexprPrefixLeaf(mp)),
			PexprPrefixLeaf(mp)),
		PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 1 == pdrgprule->Size() &&
		pruleComputeApply == (*pdrgprule)[0];
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	pruleComputeApply->Release();

	// Agg(LeftApply) and its compensation-Project alternative have the same
	// pre-unnest boundary: the subquery is in the aggregate project list, while
	// the live relational child is still the original input. A plain Global
	// GbAgg without a scalar subquery must not admit either adapter candidate;
	// real pre-unnest positive routing is covered by the native-off E2E cases.
	CDSLRule *pruleAggApply = PrulePrefix(
		mp,
		"Agg<a0 a1 f0 s0 p0>(LeftApply<p1 a2 a3 a4>(Input<t0>,Input<t1>))|"
		"Input<t2>|TableEq(t2,t0)");
	CDSLRule *pruleAggProjApply = PrulePrefix(
		mp,
		"Agg<a0 a1 f0 s0 p0>(Proj<a2 s1>(LeftApply<p1 a3 a4 a5>("
		"Input<t0>,Input<t1>)))|Input<t2>|TableEq(t2,t0)");
	CDSLRule *pruleAggDistinctApply = PrulePrefix(
		mp,
		"Agg<a0 a1 f0 s0 p0>(Proj*<a2 s1>(LeftApply<p1 a3 a4 a5>("
		"Input<t0>,Input<t1>)))|Input<t2>|TableEq(t2,t0)");
	CDSLRule *pruleAggNestedApply = PrulePrefix(
		mp,
		"Agg<a0 a1 f0 s0 p0>(Agg<a2 a3 f1 s1 p1>(LeftApply<p2 a4 a5 a6>("
		"Input<t0>,Input<t1>)))|Input<t2>|TableEq(t2,t0)");
	CDSLRule *pruleAggNestedProjApply = PrulePrefix(
		mp,
		"Agg<a0 a1 f0 s0 p0>(Agg<a2 a3 f1 s1 p1>(Proj<a4 s2>("
		"LeftApply<p2 a5 a6 a7>(Input<t0>,Input<t1>))))|Input<t2>|"
		"TableEq(t2,t0)");
	if (nullptr == pruleAggApply || nullptr == pruleAggProjApply ||
		nullptr == pruleAggDistinctApply ||
		nullptr == pruleAggNestedApply ||
		nullptr == pruleAggNestedProjApply)
	{
		CRefCount::SafeRelease(pruleAggApply);
		CRefCount::SafeRelease(pruleAggProjApply);
		CRefCount::SafeRelease(pruleAggDistinctApply);
		CRefCount::SafeRelease(pruleAggNestedApply);
		CRefCount::SafeRelease(pruleAggNestedProjApply);
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleAggApply, 0, COperator::EopLogicalGbAgg);
	pindex->Insert(pruleAggProjApply, 1, COperator::EopLogicalGbAgg);
	pindex->Insert(pruleAggDistinctApply, 2, COperator::EopLogicalGbAgg);
	pindex->Insert(pruleAggNestedApply, 3, COperator::EopLogicalGbAgg);
	pindex->Insert(pruleAggNestedProjApply, 4,
				   COperator::EopLogicalGbAgg);
	pexpr = PexprPrefixGbAgg(mp, COperator::EgbaggtypeGlobal,
							 PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 0 == pindex->UlFallbackRules() &&
		0 == pdrgprule->Size();
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	pruleAggNestedProjApply->Release();
	pruleAggNestedApply->Release();
	pruleAggDistinctApply->Release();
	pruleAggProjApply->Release();
	pruleAggApply->Release();

	// Proj* and Agg source matchers accept only canonical Global GbAgg roots.
	// The trie token must reject Local split alternatives before full matching.
	CDSLRule *pruleDistinct = PrulePrefix(
		mp,
		"Proj*<a2 s0>(InnerJoin<a0 a1>(Input<t0>,Input<t1>))|Input<t2>|"
		"TableEq(t2,t0)");
	if (nullptr == pruleDistinct)
	{
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleDistinct, 0, COperator::EopLogicalGbAgg);
	pexpr = PexprPrefixGbAgg(
		mp, COperator::EgbaggtypeGlobal,
		PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 1 == pdrgprule->Size() &&
			 pruleDistinct == (*pdrgprule)[0];
	pdrgprule->Release();
	pexpr->Release();

	pexpr = PexprPrefixGbAgg(
		mp, COperator::EgbaggtypeLocal,
		PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 0 == pdrgprule->Size();
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);

	// The semi-join-specific GbAggDeduplicate is the same logical Proj* view.
	// Its dedicated bucket still compiles the exact GbAgg prefix (no fallback)
	// and preserves the child-shape discrimination.
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleDistinct, 0,
				   COperator::EopLogicalGbAggDeduplicate);
	pexpr = PexprPrefixGbAggDeduplicate(
		mp, PexprPrefixJoin(mp, PexprPrefixLeaf(mp),
							 PexprPrefixLeaf(mp)));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 0 == pindex->UlFallbackRules() &&
			  1 == pdrgprule->Size() &&
			  pruleDistinct == (*pdrgprule)[0];
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);

	CLogicalGbAggDeduplicate *popDedup =
		GPOS_NEW(mp) CLogicalGbAggDeduplicate(mp);
	CXformSet *pxfsDedup = popDedup->PxfsCandidates(mp);
	fValid = fValid && pxfsDedup->Get(CXform::ExfDSLRuleAgg);
	pxfsDedup->Release();
	popDedup->Release();
	pruleDistinct->Release();

	// A routed LeftSemiApplyIn must retain SemiApply's exact trie prefix. A
	// fallback would hide DSL-produced alternatives in its right child group.
	CDSLRule *pruleSemiApplyIn = PrulePrefix(
		mp,
		"SemiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3>(Input<t1>))|"
		"Input<t2>|TableEq(t2,t0)");
	if (nullptr == pruleSemiApplyIn)
	{
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleSemiApplyIn, 0,
				   COperator::EopLogicalLeftSemiApplyIn);
	pexpr = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalLeftSemiApplyIn(mp), PexprPrefixLeaf(mp),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
								 PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)),
		PexprPrefixLeaf(mp));
	pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	fValid = fValid && 0 == pindex->UlFallbackRules() &&
			  1 == pdrgprule->Size() && pruleSemiApplyIn == (*pdrgprule)[0];
	pdrgprule->Release();
	pexpr->Release();
	GPOS_DELETE(pindex);
	pruleSemiApplyIn->Release();

	// A prefix ending at an adapter boundary must see every top-level memo
	// alternative in that group, while keeping their descendants opaque.
	CDSLRule *pruleAdapter = PrulePrefix(
		mp,
		"InnerJoin<a0 a1>(Input<t0>,Filter<p0 a2>(Input<t1>))|Input<t2>|"
		"TableEq(t2,t0)");
	if (nullptr == pruleAdapter)
	{
		return GPOS_FAILED;
	}
	pindex = GPOS_NEW(mp) CDSLRulePrefixIndex(mp);
	pindex->Insert(pruleAdapter, 0, COperator::EopLogicalInnerJoin);

	CDSLTestFixture fix(mp);
	CGroup *pgroupLeft = GPOS_NEW(mp) CGroup(mp);
	CGroup *pgroupRight = GPOS_NEW(mp) CGroup(mp);
	CGroup *pgroupScalar = GPOS_NEW(mp) CGroup(mp, true);
	CGroup *pgroupRoot = GPOS_NEW(mp) CGroup(mp);
	// Give the right group one outer reference supplied by the left group.
	auto *lhs = CUtils::PexprLogicalCTGDummy(mp);
	auto *rhs = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
		CUtils::PexprLogicalCTGDummy(mp), fix.PexprPredAtom(lhs->DeriveOutputColumns()->PcrAny()));
	{
		CGroupProxy gp(pgroupLeft);
		auto *props = lhs->PdpDerive();
		props->AddRef();
		gp.InitProperties(props);
		lhs->Release();
		gp.Insert(GPOS_NEW(mp) CGroupExpression(
			mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp),
			GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr,
			false /*fIntermediate*/));
	}
	{
		CGroupProxy gp(pgroupRight);
		auto *props = rhs->PdpDerive();
		props->AddRef();
		gp.InitProperties(props);
		rhs->Release();
		gp.Insert(GPOS_NEW(mp) CGroupExpression(
			mp, GPOS_NEW(mp) CLogicalProject(mp),
			GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr,
			false /*fIntermediate*/));
	}
	{
		CGroupProxy gp(pgroupScalar);
		CExpression *list = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp));
		CDrvdProp *properties = list->PdpDerive();
		properties->AddRef();
		gp.InitProperties(properties);
		list->Release();
		gp.Insert(GPOS_NEW(mp) CGroupExpression(
			mp, GPOS_NEW(mp) CScalarProjectList(mp),
			GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr,
			false /*fIntermediate*/));
	}
	CGroupExpression *pgexprRoot = nullptr;
	{
		CGroupArray *pdrgpgroup = GPOS_NEW(mp) CGroupArray(mp);
		pdrgpgroup->Append(pgroupLeft);
		pdrgpgroup->Append(pgroupRight);
		pdrgpgroup->Append(pgroupScalar);
		pgexprRoot = GPOS_NEW(mp) CGroupExpression(
			mp, GPOS_NEW(mp) CLogicalInnerJoin(mp), pdrgpgroup,
			CXform::ExfInvalid, nullptr, false /*fIntermediate*/);
		CGroupProxy gp(pgroupRoot);
		gp.InitProperties(GPOS_NEW(mp) CDrvdPropRelational(mp));
		gp.Insert(pgexprRoot);
	}
	// A single opaque binding must not hide later alternatives in the same group.
	{
		CAutoRef<CDSLRule> join(PrulePrefix(mp,
			"InnerJoin<a0 a1>(Input<t0>,Input<t1>)|Input<t2>|t2 := t0"));
		if (!join.Value()) return GPOS_FAILED;
		CDSLRulePrefixIndex direct(mp);
		direct.Insert(join.Value(), 0, COperator::EopLogicalInnerJoin);
		CAutoRef<CExpressionArray> first(direct.PdrgpexprBindings(mp, pgexprRoot));
		{
			CGroupProxy gp(pgroupRight);
			gp.Insert(GPOS_NEW(mp) CGroupExpression(
				mp, GPOS_NEW(mp) CLogicalSelect(mp),
				GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr,
				false /*fIntermediate*/));
		}
		CAutoRef<CExpressionArray> both(direct.PdrgpexprBindings(mp, pgexprRoot));
		fValid = fValid && first->Size() == 1 && both->Size() == 2 &&
			(*first.Value())[0]->Matches((*both.Value())[0]);
	}
	CExpressionArray *pdrgpexprBindings =
		pindex->PdrgpexprBindings(mp, pgexprRoot);
	BOOL fProject = false;
	BOOL fSelect = false;
	for (ULONG ul = 0; ul < pdrgpexprBindings->Size(); ul++)
	{
		CExpression *pexprBinding = (*pdrgpexprBindings)[ul];
		auto *scalar = (*pexprBinding)[2];
		fValid = fValid && 0 == scalar->Arity() && scalar->Pgexpr() &&
			scalar->Pgexpr()->Pgroup() == pgroupScalar &&
			scalar->PdpDerive() == pgroupScalar->Pdp();
		fProject = fProject || COperator::EopLogicalProject ==
								 (*pexprBinding)[1]->Pop()->Eopid();
		fSelect = fSelect || COperator::EopLogicalSelect ==
							   (*pexprBinding)[1]->Pop()->Eopid();
	}
	fValid = fValid && 2 == pdrgpexprBindings->Size() && fProject && fSelect;
	// Multiple trie witnesses must retain the first tree and its order. Hash
	// collisions still need structural comparison, not pointer/hash equality.
	{
		CGroupProxy gp(pgroupRight);
		for (ULONG i = 0; i < 64; ++i)
			gp.Insert(GPOS_NEW(mp) CGroupExpression(
				mp, GPOS_NEW(mp) CLogicalSelect(mp),
				GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr, false));
	}
	CExpressionArray *repeated = pindex->PdrgpexprBindings(mp, pgexprRoot);
	fValid = fValid && repeated->Size() == pdrgpexprBindings->Size();
	for (ULONG i = 0; fValid && i < repeated->Size(); ++i)
		fValid = (*repeated)[i]->Matches((*pdrgpexprBindings)[i]) &&
			(*(*repeated)[i])[1]->Pgexpr() == (*(*pdrgpexprBindings)[i])[1]->Pgexpr();
	repeated->Release();
	auto *fallbackBindings = fallbackOnly.PdrgpexprBindings(mp, pgexprRoot);
	fValid = fValid && 1 == fallbackBindings->Size() &&
		(*fallbackBindings)[0]->Pgexpr() == pgexprRoot &&
		(*fallbackBindings)[0]->Matches((*pdrgpexprBindings)[0]);
	fallbackBindings->Release();

	// Two left alternatives reach the same trie state. Keep both ordered
	// pairs per left input, sharing the right Select across the two pairs.
	{
		CGroupProxy gp(pgroupLeft);
		gp.Insert(GPOS_NEW(mp) CGroupExpression(
			mp, GPOS_NEW(mp) CLogicalProject(mp),
			GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr, false));
	}
	auto *pairs = pindex->PdrgpexprBindings(mp, pgexprRoot);
	fValid = fValid && 4 == pairs->Size() &&
		(*pairs)[0]->Matches((*pdrgpexprBindings)[0]) &&
		(*pairs)[1]->Matches((*pdrgpexprBindings)[1]) &&
		(*(*pairs)[2])[0]->Pop()->Eopid() == COperator::EopLogicalProject &&
		(*(*pairs)[0])[0] == (*(*pairs)[1])[0] &&
		(*(*pairs)[0])[1] == (*(*pairs)[2])[1] &&
		(*(*pairs)[0])[2] == (*(*pairs)[3])[2] &&
		(*(*pairs)[3])[0] == (*(*pairs)[2])[0] &&
		(*(*pairs)[3])[1] == (*(*pairs)[1])[1];
	// The first exact subtree also participates in the next sibling binding.
	auto *nestedJoin = PrulePrefix(mp,
		"InnerJoin<p0 a0 a1>(InnerJoin<p1 a2 a3>(Input<t0>,Input<t1>),Input<t2>)|Input<t0>|");
	GPOS_UNITTEST_ASSERT(nestedJoin);
	CDSLRulePrefixIndex nestedJoinIndex(mp);
	nestedJoinIndex.Insert(nestedJoin, 0, COperator::EopLogicalInnerJoin);
	nestedJoin->Release();
	// No left alternative is a join. Only detailed tracing needs the rejected tree.
	for (BOOL trace : {false, true})
	{
		CAutoTraceFlag flag(EopttracePrintDSLRule, trace);
		CAutoRef<CExpressionArray> rejected(nestedJoinIndex.PdrgpexprBindings(mp, pgexprRoot));
		GPOS_UNITTEST_ASSERT(rejected->Size() == ULONG(trace));
	}
	auto *parent = GPOS_NEW(mp) CGroup(mp);
	auto *children = GPOS_NEW(mp) CGroupArray(mp);
	for (auto *child : {pgroupRoot, pgroupRight, pgroupScalar}) children->Append(child);
	auto *join = GPOS_NEW(mp) CGroupExpression(mp, GPOS_NEW(mp) CLogicalInnerJoin(mp),
		children, CXform::ExfInvalid, nullptr, false);
	{
		CGroupProxy gp(parent);
		gp.InitProperties(GPOS_NEW(mp) CDrvdPropRelational(mp));
		gp.Insert(join);
	}
	auto *trees = nestedJoinIndex.PdrgpexprBindings(mp, join);
	GPOS_UNITTEST_ASSERT(8 == trees->Size() && (*(*trees)[0])[0] == (*(*trees)[1])[0]);
	for (ULONG i = 0; i < trees->Size(); ++i)
		GPOS_UNITTEST_ASSERT((*(*trees)[i])[0]->Matches((*pairs)[i / 2]) &&
			(*(*trees)[i])[1]->Matches((*(*pairs)[i % 2])[1]));
	trees->Release();
	parent->Release();
	pairs->Release();
	pdrgpexprBindings->Release();
	GPOS_DELETE(pindex);
	pruleAdapter->Release();

	// Shared correlated carriers have different row and Boolean semantics.
	auto *applyRule = PrulePrefix(mp,
		"LeftApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|Input<t2>|t2 := t0");
	GPOS_UNITTEST_ASSERT(applyRule && applyRule->FUsesTypedBindings());
	CDSLRulePrefixIndex applies(mp);
	auto *uncorrelated = PrulePrefix(mp,
		"LeftApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|Input<t2>|t2 := t0;AttrsEmpty(a2)");
	GPOS_UNITTEST_ASSERT(uncorrelated && uncorrelated->FUsesTypedBindings());
	applies.Insert(uncorrelated, 0, COperator::EopLogicalLeftOuterCorrelatedApply);
	uncorrelated->Release();
	for (auto origin : {COperator::EopScalarSubquery, COperator::EopScalarSubqueryExists,
						COperator::EopScalarSubqueryAny})
	{
		CColRefArray *columns = nullptr;
		auto *inner = fix.PexprLogicalGet("rhs", 1, &columns);
		columns->AddRef();
		auto *children = GPOS_NEW(mp) CGroupArray(mp);
		for (auto *child : {pgroupLeft, pgroupRight, pgroupScalar}) children->Append(child);
		auto *apply = GPOS_NEW(mp) CGroupExpression(mp,
			GPOS_NEW(mp) CLogicalLeftOuterCorrelatedApply(mp, columns, origin),
			children, CXform::ExfInvalid, nullptr, false);
		{
			CGroupProxy gp(pgroupRoot);
			gp.Insert(apply);
		}
		if (origin == COperator::EopScalarSubquery)
		{
			auto *rejected = applies.PdrgpexprBindings(mp, apply);
			GPOS_UNITTEST_ASSERT(0 == rejected->Size());
			rejected->Release();
			// A second rule can consume the same correlated root.
			applies.Insert(applyRule, 1, COperator::EopLogicalLeftOuterCorrelatedApply);
			applyRule->Release();
		}
		auto *matches = applies.PdrgpexprBindings(mp, apply);
		GPOS_UNITTEST_ASSERT(matches->Size() == (origin == COperator::EopScalarSubquery ? 4 : 0));
		matches->Release();
		inner->Release();
	}

	// A typed Agg(Filter) inspects the aggregate input, even if the group's
	// representative is a Project and the Select was inserted later.
	CDSLRule *aggFilter = PrulePrefix(mp,
		"Agg<a0 a1 a2 f0 s0 p0>(Filter<p1 a3>(Input<t0>))|Input<t1>|t1 := t0");
	GPOS_UNITTEST_ASSERT(nullptr != aggFilter && aggFilter->FUsesTypedBindings());
	CDSLRulePrefixIndex aggIndex(mp);
	aggIndex.Insert(aggFilter, 0, COperator::EopLogicalGbAgg);
	CGroupArray *aggChildren = GPOS_NEW(mp) CGroupArray(mp);
	aggChildren->Append(pgroupRight);
	aggChildren->Append(pgroupScalar);
	CGroupExpression *agg = GPOS_NEW(mp) CGroupExpression(mp,
		GPOS_NEW(mp) CLogicalGbAgg(mp, GPOS_NEW(mp) CColRefArray(mp), COperator::EgbaggtypeGlobal),
		aggChildren, CXform::ExfInvalid, nullptr, false);
	CGroup *aggGroup = GPOS_NEW(mp) CGroup(mp);
	{
		CGroupProxy gp(aggGroup);
		gp.InitProperties(GPOS_NEW(mp) CDrvdPropRelational(mp));
		gp.Insert(agg);
	}
	CExpressionArray *bindings = aggIndex.PdrgpexprBindings(mp, agg);
	fProject = false;
	fSelect = false;
	for (ULONG i = 0; i < bindings->Size(); ++i)
	{
		const auto op = (*(*bindings)[i])[0]->Pop()->Eopid();
		fProject |= COperator::EopLogicalProject == op;
		fSelect |= COperator::EopLogicalSelect == op;
	}
	fValid = fValid && fProject && fSelect && 2 == bindings->Size();
	bindings->Release();

	CDSLRule *opaque = PrulePrefix(mp, "Agg<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|t1 := t0");
	GPOS_UNITTEST_ASSERT(nullptr != opaque);
	CDSLRulePrefixIndex opaqueIndex(mp);
	opaqueIndex.Insert(opaque, 0, COperator::EopLogicalGbAgg);
	bindings = opaqueIndex.PdrgpexprBindings(mp, agg);
	fValid = fValid && 1 == bindings->Size();
	bindings->Release();

	// Plain Select, HAVING and a scalar subquery share the Select bucket.
	CDSLRule *exists = PrulePrefix(mp, "Exists(Input<t0>,Input<t1>)|Input<t2>|t2 := t0");
	CDSLRule *capture = PrulePrefix(mp,
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Bind<n2 a3>(Input<t1>))|"
		"t1 := t0;Context(n0) := p0;Subquery(a2,t2) := n0;"
		"n2 := n0;a3 := a2;n1 := Column(a2);p1 := Context(p0,n1);a1 := ScalarDeps(p1)");
	GPOS_UNITTEST_ASSERT(nullptr != exists && nullptr != capture);
	CDSLRulePrefixIndex selectIndex(mp);
	selectIndex.Insert(opaque, 0, COperator::EopLogicalSelect);
	selectIndex.Insert(exists, 1, COperator::EopLogicalSelect);
	selectIndex.Insert(capture, 2, COperator::EopLogicalSelect);
	auto *nestedExists = PrulePrefix(mp,
		"Filter<p0 a0>(Input<t0>)|Input<t1>|t1 := t0;Context(n0) := p0;"
		"BoolValue(p1) := n0;Exists(t2) := p1");
	GPOS_UNITTEST_ASSERT(nestedExists);
	selectIndex.Insert(nestedExists, 3, COperator::EopLogicalSelect);
	nestedExists->Release();
	for (BOOL having : {false, true})
		for (BOOL subquery : {false, true})
		for (BOOL scalar : {false, true})
		{
			auto *child = having ? PexprPrefixGbAgg(mp, COperator::EgbaggtypeGlobal,
												   PexprPrefixLeaf(mp)) : PexprPrefixLeaf(mp);
			auto *predicate = subquery
				? GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), PexprPrefixLeaf(mp))
				: CUtils::PexprScalarConstBool(mp, true);
			if (scalar)
			{
				auto *input = CUtils::PexprLogicalCTGDummy(mp);
				auto *value = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubquery(
					mp, input->DeriveOutputColumns()->PcrAny(), false, false), input);
				predicate = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd),
					predicate, CUtils::PexprIsNull(mp, value));
			}
			auto *select = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), child, predicate);
			auto *rules = selectIndex.PdrgpruleCandidates(mp, select);
			// Exists requires the complete predicate. Context can also find it inside AND.
			ULONG i = 0;
			for (auto *expected : {having ? opaque : nullptr, subquery && !scalar ? exists : nullptr,
								   scalar ? capture : nullptr, subquery ? nestedExists : nullptr})
				if (expected)
				{
					GPOS_UNITTEST_ASSERT(i < rules->Size() && (*rules)[i] == expected);
					++i;
				}
			GPOS_UNITTEST_ASSERT(i == rules->Size());
			rules->Release();
			select->Release();
		}
	// A typed Filter sees the whole predicate. HAVING can serve as either
	// a nested Filter or an aggregate, while a direct GbAgg is only the latter.
	auto *chain = PrulePrefix(mp, "Filter<p0 a0>(Filter<p1 a1>(Input<t0>))|Input<t1>|t1 := t0");
	auto *group = PrulePrefix(mp, "Filter<p0 a0>(Agg<a1 a2 a3 f0 s0 p1>(Input<t0>))|Input<t1>|t1 := t0");
	auto *both = PrulePrefix(mp, "Filter<And(p0,p1) a0>(Input<t0>)|Input<t1>|t1 := t0");
	auto *either = PrulePrefix(mp, "Filter<Or(p0,p1) a0>(Input<t0>)|Input<t1>|t1 := t0");
	GPOS_UNITTEST_ASSERT(chain && group && both && either);
	CDSLRulePrefixIndex filters(mp);
	for (auto *rule : {chain, group, both, either})
		filters.Insert(rule, filters.UlRules(), COperator::EopLogicalSelect);
	for (BOOL having : {false, true})
		for (auto op : {CScalarBoolOp::EboolopAnd, CScalarBoolOp::EboolopOr})
		{
			auto *input = PexprPrefixGbAgg(mp, COperator::EgbaggtypeGlobal, PexprPrefixLeaf(mp));
			if (having)
				input = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
					input, CUtils::PexprScalarConstBool(mp, true));
			auto *predicate = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp, op),
				CUtils::PexprScalarConstBool(mp, true), CUtils::PexprScalarConstBool(mp, false));
			auto *select = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), input, predicate);
			auto *rules = filters.PdrgpruleCandidates(mp, select);
			fValid = fValid && rules->Size() == 2 + ULONG(having) &&
				(!having || (*rules)[0] == chain) && (*rules)[ULONG(having)] == group &&
				(*rules)[1 + ULONG(having)] == (op == CScalarBoolOp::EboolopAnd ? both : either);
			rules->Release();
			select->Release();
		}
	for (auto *rule : {chain, group, both, either}) rule->Release();

	// The dedicated dedup bucket stops before a nested DISTINCT. Preserve
	// Select carriers here so the matcher can inspect a hidden Local stage.
	auto *nested = PrulePrefix(mp,
		"Proj*<a1 s1>(Proj*<a0 s0>(Input<t0>))|Proj*<a1 s1>(Input<t0>)|AttrsSub(a1,s0)");
	GPOS_UNITTEST_ASSERT(nested);
	CDSLRulePrefixIndex nestedIndex(mp);
	nestedIndex.Insert(nested, 0, COperator::EopLogicalGbAggDeduplicate);
	nested->Release();
	// A dedicated dedup bucket has no literal trie edge for its child.
	auto *groupedJoin = PrulePrefix(mp,
		"Proj*<a2 s0>(InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>))|Input<t0>|");
	GPOS_UNITTEST_ASSERT(groupedJoin);
	CDSLRulePrefixIndex groupedJoinIndex(mp);
	groupedJoinIndex.Insert(groupedJoin, 0, COperator::EopLogicalGbAggDeduplicate);
	groupedJoin->Release();
	for (auto *child : {PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp)),
			PexprPrefixGbAgg(mp, COperator::EgbaggtypeGlobal, PexprPrefixLeaf(mp)),
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
				PexprPrefixLeaf(mp), CUtils::PexprScalarConstBool(mp, true))})
	{
		auto *expr = PexprPrefixGbAggDeduplicate(mp, child);
		auto *rules = nestedIndex.PdrgpruleCandidates(mp, expr);
		const BOOL possible = child->Pop()->Eopid() != COperator::EopLogicalInnerJoin;
		GPOS_UNITTEST_ASSERT(rules->Size() == ULONG(possible));
		rules->Release();
		rules = groupedJoinIndex.PdrgpruleCandidates(mp, expr);
		GPOS_UNITTEST_ASSERT(rules->Size() == ULONG(child->Pop()->Eopid() == COperator::EopLogicalInnerJoin));
		rules->Release();
		expr->Release();
	}

	// A complete ON predicate is visible both directly and under DISTINCT.
	for (BOOL grouped : {false, true})
	{
		auto *rule = PrulePrefix(mp, grouped
			? "Proj*<a2 s0>(InnerJoin<And(p0,p1) a0 a1>(Input<t0>,Input<t1>))|Input<t0>|"
			: "InnerJoin<And(p0,p1) a0 a1>(Input<t0>,Input<t1>)|Input<t0>|");
		GPOS_UNITTEST_ASSERT(rule);
		CDSLRulePrefixIndex index(mp);
		index.Insert(rule, 0, rule->EopidSrcRoot());
		rule->Release();
		for (auto op : {CScalarBoolOp::EboolopAnd, CScalarBoolOp::EboolopOr})
		{
			auto *predicate = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp, op),
				CUtils::PexprScalarConstBool(mp, true), CUtils::PexprScalarConstBool(mp, false));
			auto *expr = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalInnerJoin(mp),
				PexprPrefixLeaf(mp), PexprPrefixLeaf(mp), predicate);
			if (grouped) expr = PexprPrefixGbAgg(mp, COperator::EgbaggtypeGlobal, expr);
			auto *rules = index.PdrgpruleCandidates(mp, expr);
			GPOS_UNITTEST_ASSERT(rules->Size() == ULONG(op == CScalarBoolOp::EboolopAnd));
			rules->Release();
			expr->Release();
		}
	}

	// HAVING changes the aggregate shell, never the required join below it.
	auto *groupJoin = PrulePrefix(mp,
		"Agg<a0 a1 a2 f0 s0 p0>(InnerJoin<p1 a3 a4>(Input<t0>,Input<t1>))|Input<t0>|");
	GPOS_UNITTEST_ASSERT(groupJoin);
	CDSLRulePrefixIndex havingIndex(mp);
	havingIndex.Insert(groupJoin, 0, COperator::EopLogicalSelect);
	groupJoin->Release();
	for (BOOL joined : {false, true})
	{
		auto *input = joined ? PexprPrefixJoin(mp, PexprPrefixLeaf(mp), PexprPrefixLeaf(mp))
			: CUtils::PexprLogicalCTGDummy(mp);
		auto *expr = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			PexprPrefixGbAgg(mp, COperator::EgbaggtypeGlobal, input), CUtils::PexprScalarConstBool(mp, true));
		auto *rules = havingIndex.PdrgpruleCandidates(mp, expr);
		GPOS_UNITTEST_ASSERT(rules->Size() == ULONG(joined));
		rules->Release();
		expr->Release();
	}

	// Only the side referenced by ON violates AttrsEmpty. A constant uses neither side.
	auto *onGroup = GPOS_NEW(mp) CGroup(mp, true);
	{
		auto *cols = CDrvdPropRelational::GetRelationalProperties(pgroupLeft->Pdp())->GetOutputColumns();
		auto *ident = CUtils::PexprScalarIdent(mp, cols->PcrAny());
		CGroupProxy gp(onGroup);
		ident->PdpDerive()->AddRef();
		gp.InitProperties(ident->PdpDerive());
		ident->Pop()->AddRef();
		gp.Insert(GPOS_NEW(mp) CGroupExpression(mp, ident->Pop(),
			GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr, false));
		ident->Release();
	}
	onGroup->CreateScalarExpression();
	auto *onChildren = GPOS_NEW(mp) CGroupArray(mp);
	for (auto *child : {pgroupLeft, pgroupRight, onGroup}) onChildren->Append(child);
	auto *onJoin = GPOS_NEW(mp) CGroupExpression(mp, GPOS_NEW(mp) CLogicalInnerJoin(mp),
		onChildren, CXform::ExfInvalid, nullptr, false);
	{
		CGroupProxy gp(pgroupRoot);
		gp.Insert(onJoin);
	}
	CDSLRulePrefixIndex onIndex(mp);
	for (const auto *text : {
			 "InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Input<t0>|AttrsEmpty(a0)",
			 "InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Input<t0>|AttrsEmpty(a1)"})
	{
		auto *rule = PrulePrefix(mp, text);
		GPOS_UNITTEST_ASSERT(rule);
		onIndex.Insert(rule, onIndex.UlRules(), rule->EopidSrcRoot());
		rule->Release();
		auto *matches = onIndex.PdrgpexprBindings(mp, onJoin);
		GPOS_UNITTEST_ASSERT((matches->Size() != 0) == (onIndex.UlRules() == 2));
		matches->Release();
	}
	for (ULONG side = 0; side < 3; ++side)
	{
		auto *left = CUtils::PexprLogicalCTGDummy(mp);
		auto *right = CUtils::PexprLogicalCTGDummy(mp);
		auto *pred = 2 == side ? CUtils::PexprScalarConstBool(mp, true)
			: fix.PexprPredAtom((side ? right : left)->DeriveOutputColumns()->PcrAny());
		auto *join = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalInnerJoin(mp), left, right, pred);
		auto *rules = onIndex.PdrgpruleCandidates(mp, join);
		GPOS_UNITTEST_ASSERT(2 == side ? 2 == rules->Size() :
			1 == rules->Size() && (*rules)[0] == (*onIndex.Rules())[1 - side]);
		rules->Release();
		join->Release();
	}

	// A nested Filter can still see a correlated or subquery ON predicate.
	CDSLRulePrefixIndex projectedFilter(mp);
	auto *filter = PrulePrefix(mp,
		"Compute<e0 a0 s0>(Filter<p0 a1 a2>(Input<t0>))|Input<t1>|t1 := t0");
	GPOS_UNITTEST_ASSERT(filter);
	projectedFilter.Insert(filter, 0, COperator::EopLogicalProject);
	filter->Release();
	auto *pushed = PrulePrefix(mp,
		"Compute<e0 a0 s0>(Filter<p0 a1>(InnerJoin<a1 a2>(Input<t0>,Input<t1>)))|Input<t2>|t2 := t0");
	GPOS_UNITTEST_ASSERT(pushed);
	projectedFilter.Insert(pushed, 1, COperator::EopLogicalProject);
	pushed->Release();
	CAutoRef<CExpression> outer(CUtils::PexprLogicalCTGDummy(mp));
	for (auto *pred : {CUtils::PexprScalarConstBool(mp, true),
			fix.PexprPredAtom(outer->DeriveOutputColumns()->PcrAny()),
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp),
				CUtils::PexprLogicalCTGDummy(mp))})
	{
		auto *join = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalInnerJoin(mp),
			CUtils::PexprLogicalCTGDummy(mp), CUtils::PexprLogicalCTGDummy(mp), pred);
		CAutoRef<CExpression> project(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalProject(mp), join, PexprPrefixLeaf(mp)));
		CAutoRef<CDSLRuleArray> rules(projectedFilter.PdrgpruleCandidates(mp, project.Value()));
		GPOS_UNITTEST_ASSERT(rules->Size() == (CUtils::FScalarConstTrue(pred) ? 1UL : 2UL));
		GPOS_UNITTEST_ASSERT((*rules.Value())[rules->Size() - 1] == pushed);
	}

	// The required right child can arrive after the first binding attempt.
	auto *right = PrulePrefix(mp,
		"InnerJoin<p0 a0 a1>(Input<t0>,MaxOneRow(Input<t1>))|Input<t0>|");
	GPOS_UNITTEST_ASSERT(right);
	CDSLRulePrefixIndex exact(mp);
	exact.Insert(right, 0, COperator::EopLogicalInnerJoin);
	right->Release();
	bindings = exact.PdrgpexprBindings(mp, pgexprRoot);
	GPOS_UNITTEST_ASSERT(!bindings->Size());
	bindings->Release();
	{
		CGroupProxy gp(pgroupRight);
		auto *children = GPOS_NEW(mp) CGroupArray(mp);
		children->Append(pgroupLeft);
		gp.Insert(GPOS_NEW(mp) CGroupExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp),
			children, CXform::ExfInvalid, nullptr, false));
	}
	bindings = exact.PdrgpexprBindings(mp, pgexprRoot);
	BOOL found = false;
	for (ULONG i = 0; i < bindings->Size(); ++i)
		found |= COperator::EopLogicalMaxOneRow == (*(*bindings)[i])[1]->Pop()->Eopid();
	GPOS_UNITTEST_ASSERT(found);
	bindings->Release();

	capture->Release();
	exists->Release();
	opaque->Release();
	aggGroup->Release();
	aggFilter->Release();
	pgroupRoot->Release();
	onGroup->Release();
	pgroupScalar->Release();
	pgroupRight->Release();
	pgroupLeft->Release();

	return fValid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLEngineTest::EresUnittest_DSLProvenance()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	CGroupExpression *pgexprBase = GPOS_NEW(mp) CGroupExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), GPOS_NEW(mp) CGroupArray(mp),
		CXform::ExfInvalid, nullptr, false /*fIntermediate*/);
	CGroupExpression *pgexprNative = GPOS_NEW(mp) CGroupExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), GPOS_NEW(mp) CGroupArray(mp),
		CXform::ExfSelect2Filter, pgexprBase, false /*fIntermediate*/);
	CGroupExpression *pgexprDSL = GPOS_NEW(mp) CGroupExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), GPOS_NEW(mp) CGroupArray(mp),
		CXform::ExfDSLRuleSelect, pgexprNative, false /*fIntermediate*/);
	CGroupExpression *pgexprNativeAfterDSL = GPOS_NEW(mp) CGroupExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), GPOS_NEW(mp) CGroupArray(mp),
		CXform::ExfSelect2Filter, pgexprDSL, false /*fIntermediate*/);

	const BOOL fValid =
		!CGroupExpression::FDSLRuleXform(CXform::ExfSelect2Filter) &&
		CGroupExpression::FDSLRuleXform(CXform::ExfDSLRuleSelect) &&
		CGroupExpression::FDSLRuleXform(CXform::ExfDSLRuleLimit) &&
		CGroupExpression::FDSLRuleXform(CXform::ExfDSLRuleFullJoin) &&
		!pgexprBase->FHasDSLProvenance() &&
		!pgexprNative->FHasDSLProvenance() &&
		pgexprDSL->FHasDSLProvenance() &&
		pgexprNativeAfterDSL->FHasDSLProvenance();

	pgexprNativeAfterDSL->Release();
	pgexprDSL->Release();
	pgexprNative->Release();
	pgexprBase->Release();
	return fValid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLEngineTest::EresUnittest_UnorderedMemoHash()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CGroup *left = GPOS_NEW(mp) CGroup(mp);
	CGroup *right = GPOS_NEW(mp) CGroup(mp);
	{
		CGroupProxy gp(left);
		gp.SetId(1);
	}
	{
		CGroupProxy gp(right);
		gp.SetId(2);
	}
	BOOL valid = true;
	for (ULONG ordered = 0; ordered < 2; ++ordered)
	{
		CGroupExpression *exprs[2];
		for (ULONG reverse = 0; reverse < 2; ++reverse)
		{
			CGroupArray *children = GPOS_NEW(mp) CGroupArray(mp);
			children->Append(reverse ? right : left);
			children->Append(reverse ? left : right);
			COperator *op = ordered
				? static_cast<COperator *>(GPOS_NEW(mp) CLogicalSelect(mp))
				: static_cast<COperator *>(GPOS_NEW(mp) CScalarProjectList(mp));
			exprs[reverse] = GPOS_NEW(mp) CGroupExpression(
				mp, op, children, CXform::ExfInvalid, nullptr, false);
		}
		valid &= exprs[0]->Matches(exprs[1]) == (0 == ordered);
		if (!ordered)
		{
			valid &= exprs[0]->HashValue() == exprs[1]->HashValue();
		}
		exprs[1]->Release();
		exprs[0]->Release();
	}
	right->Release();
	left->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLEngineTest::EresUnittest_ReachableTransientEmptyGroup()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	CGroup *pgroupParent = GPOS_NEW(mp) CGroup(mp);
	CGroup *pgroupEmpty = GPOS_NEW(mp) CGroup(mp);
	CGroup *pgroupOther = GPOS_NEW(mp) CGroup(mp);
	CGroup *pgroupLast = GPOS_NEW(mp) CGroup(mp);
	{
		CGroupProxy gp(pgroupParent);
		gp.SetId(0);
	}
	{
		CGroupProxy gp(pgroupEmpty);
		gp.SetId(1);
	}
	{
		CGroupProxy gp(pgroupOther);
		gp.SetId(2);
	}
	{
		CGroupProxy gp(pgroupLast);
		gp.SetId(3);
	}

	CGroupArray *pdrgpgroup = GPOS_NEW(mp) CGroupArray(mp);
	pdrgpgroup->Append(pgroupEmpty);
	CGroupExpression *pgexpr = GPOS_NEW(mp) CGroupExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pdrgpgroup,
		CXform::ExfInvalid, nullptr, false /*fIntermediate*/);
	{
		CGroupProxy gp(pgroupParent);
		gp.Insert(pgexpr);
	}

	BOOL fValid = CGroup::FReachable(mp, pgroupParent, pgroupEmpty) &&
						!CGroup::FReachable(mp, pgroupParent, pgroupOther);
	// Marking duplicates does not move expressions yet. Reachability must
	// retain the alias's edges until MergeGroup transfers them to the master.
	pgroupParent->AddDuplicateGrp(pgroupOther);
	pgroupParent->ResolveDuplicateMaster();
	fValid &= CGroup::FReachable(mp, pgroupParent, pgroupEmpty) &&
		CGroup::FReachable(mp, pgroupOther, pgroupEmpty) &&
		CGroup::FReachable(mp, pgroupParent, pgroupOther) &&
		CGroup::FReachable(mp, pgroupOther, pgroupParent) &&
		!CGroup::FReachable(mp, pgroupEmpty, pgroupParent);
	// Compress a longer alias chain and join an already equivalent pair.
	// Neither operation may lose members or split their traversal ring.
	pgroupOther->AddDuplicateGrp(pgroupLast);
	pgroupParent->ResolveDuplicateMaster();
	pgroupParent->AddDuplicateGrp(pgroupLast);
	pgroupLast->AddDuplicateGrp(pgroupParent);
	fValid &= CGroup::FReachable(mp, pgroupLast, pgroupEmpty) &&
		CGroup::FReachable(mp, pgroupOther, pgroupEmpty) &&
		!CGroup::FReachable(mp, pgroupEmpty, pgroupLast);
	pgroupParent->MergeGroup();
	pgroupOther->MergeGroup();
	fValid &= CGroup::FReachable(mp, pgroupOther, pgroupEmpty) &&
		CGroup::FReachable(mp, pgroupParent, pgroupEmpty) &&
		CGroup::FReachable(mp, pgroupLast, pgroupEmpty);

	pgroupLast->Release();
	pgroupOther->Release();
	pgroupEmpty->Release();
	pgroupParent->Release();
	return fValid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLEngineTest::EresUnittest_CapabilityMetadata()
{
	// Exercise every compatible layout as well as the canonical signature.
	const auto valid = CDSLOpKindTable::FValidSymbolCount;
	if (valid(EdslopSentinel, 0) || valid(EdslopInnerJoin, 6) ||
		valid(EdslopAntiApplyNotIn, 0) || valid(EdslopUnion, 1) ||
		!valid(EdslopLeftOuterApply, 0) || !valid(EdslopExists, 3) ||
		!valid(EdslopAgg, 5) || !valid(EdslopProj, 3) ||
		EdslsymExpr != CDSLOpKindTable::EsymkindAt(EdslopProj, 2, 3, EdslsortNone) ||
		EdslsymOrder != CDSLOpKindTable::EsymkindAt(EdslopSort, 0, 1, EdslsortSpec) ||
		EdslsymFunc != CDSLOpKindTable::EsymkindAt(EdslopAgg, 2, 5, EdslsortNone) ||
		EdslsymPred != CDSLOpKindTable::EsymkindAt(EdslopInnerJoin, 2, 5, EdslsortNone) ||
		EdslsymPred != CDSLOpKindTable::EsymkindAt(EdslopFullJoin, 0, 3, EdslsortNone))
		return GPOS_FAILED;

	if (CDSLOpKindTable::FMatcherSupported(EdslopSentinel) ||
		CDSLOpKindTable::FInstantiatorSupported(EdslopSentinel) ||
		COperator::EopSentinel != CDSLOpKindTable::Eopid(EdslopSentinel, true))
	{
		return GPOS_FAILED;
	}

	for (ULONG ul = 0; ul < EdslopSentinel; ul++)
	{
		const EDslOpKind edslop = static_cast<EDslOpKind>(ul);
		if (!valid(edslop, CDSLOpKindTable::UlSyms(edslop)) ||
			valid(edslop, GPOPT_DSL_MAX_OP_SYMS + 1))
			return GPOS_FAILED;
		for (ULONG count = 1; count <= GPOPT_DSL_MAX_OP_SYMS; ++count)
		{
			if (!valid(edslop, count)) continue;
			for (ULONG pos = 0; pos < count; ++pos)
			{
				const auto type = CDSLOpKindTable::EsymkindAt(edslop, pos, count, EdslsortNone);
				if (EdslsymSentinel == type ||
					(count == CDSLOpKindTable::UlSyms(edslop) &&
					 type != CDSLOpKindTable::EsymkindAt(edslop, pos)))
					return GPOS_FAILED;
			}
		}

		const BOOL hasDistinctRoot = EdslopProj == edslop || EdslopUnion == edslop ||
			EdslopIntersect == edslop || EdslopExcept == edslop;
		if (hasDistinctRoot != (CDSLOpKindTable::Eopid(edslop, false) !=
								CDSLOpKindTable::Eopid(edslop, true)))
		{
			return GPOS_FAILED;
		}
		const BOOL fMatcherExpected = EdslopAssertMaxOneRow != edslop &&
			EdslopBind != edslop;
		const BOOL fInstantiatorExpected = EdslopMaxOneRow != edslop &&
			EdslopCTEConsumer != edslop && EdslopCTEAnchor != edslop;
		if (fMatcherExpected != CDSLOpKindTable::FMatcherSupported(edslop) ||
			fInstantiatorExpected !=
				CDSLOpKindTable::FInstantiatorSupported(edslop))
		{
			return GPOS_FAILED;
		}
	}

	if (CDSLOpKindTable::FSourceRootDispatchSupported(EdslopInput, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(EdslopFilter, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(EdslopProj, true) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(EdslopSort, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(EdslopLimit, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(EdslopWindowRows, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(EdslopWindowFrame, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(EdslopMaxOneRow, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(
			EdslopCTEConsumer, false) ||
		!CDSLOpKindTable::FSourceRootDispatchSupported(
			EdslopCTEAnchor, false) ||
		CDSLOpKindTable::FSourceRootDispatchSupported(
			EdslopAssertMaxOneRow, false))
	{
		return GPOS_FAILED;
	}

	for (ULONG ul = 0; ul < EdslconSentinel; ul++)
	{
		const auto kind = static_cast<EDslConstraintKind>(ul);
		const auto type = CDSLConstraintKindTable::EsymkindEquality(kind);
		if (!CDSLConstraintKindTable::FCheckerSupported(kind) ||
			(EdslsymSentinel != type &&
			 (2 != CDSLConstraintKindTable::UlArity(kind) ||
			  kind != CDSLConstraintKindTable::EdslconEquality(type))))
		{
			return GPOS_FAILED;
		}
	}
	if (EdslconSentinel != CDSLConstraintKindTable::EdslconEquality(EdslsymSentinel) ||
		EdslsymSentinel != CDSLConstraintKindTable::EsymkindEquality(EdslconAttrsSub))
	{
		return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLEngineTest::EresUnittest_LimitShellDispatch()
{
	CXformFactory *pxff = CXformFactory::Pxff();
	CXform *pxform =
		(nullptr == pxff) ? nullptr : pxff->Pxf("CXformDSLRule_Limit");
	if (nullptr == pxform || CXform::ExfDSLRuleLimit != pxform->Exfid() ||
		!pxform->FExploration() || pxform->FImplementation())
	{
		return GPOS_FAILED;
	}

	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CLogicalLimit *popLimit = GPOS_NEW(mp) CLogicalLimit(mp);
	CXformSet *pxfs = popLimit->PxfsCandidates(mp);
	GPOS_RESULT eres = pxfs->Get(CXform::ExfDSLRuleLimit) ? GPOS_OK
													 : GPOS_FAILED;
	pxfs->Release();
	popLimit->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLEngineTest::EresUnittest_UnionShellsDispatch
//
//	@doc:
//		Both set-op shells are registered as exploration xforms and both logical
//		operators advertise the corresponding id to the scheduler.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLEngineTest::EresUnittest_UnionShellsDispatch()
{
	CXformFactory *pxff = CXformFactory::Pxff();
	if (nullptr == pxff)
	{
		return GPOS_FAILED;
	}

	CXform *pxformUnion = pxff->Pxf("CXformDSLRule_Union");
	CXform *pxformUnionAll = pxff->Pxf("CXformDSLRule_UnionAll");
	if (nullptr == pxformUnion || nullptr == pxformUnionAll ||
		CXform::ExfDSLRuleUnion != pxformUnion->Exfid() ||
		CXform::ExfDSLRuleUnionAll != pxformUnionAll->Exfid() ||
		!pxformUnion->FExploration() || pxformUnion->FImplementation() ||
		!pxformUnionAll->FExploration() || pxformUnionAll->FImplementation() ||
		pxformUnion != pxff->Pxf(CXform::ExfDSLRuleUnion) ||
		pxformUnionAll != pxff->Pxf(CXform::ExfDSLRuleUnionAll))
	{
		return GPOS_FAILED;
	}

	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CLogicalUnion *popUnion = GPOS_NEW(mp) CLogicalUnion(mp);
	CLogicalUnionAll *popUnionAll = GPOS_NEW(mp) CLogicalUnionAll(mp);
	CXformSet *pxfsUnion = popUnion->PxfsCandidates(mp);
	CXformSet *pxfsUnionAll = popUnionAll->PxfsCandidates(mp);

	GPOS_RESULT eres =
		pxfsUnion->Get(CXform::ExfDSLRuleUnion) &&
		pxfsUnionAll->Get(CXform::ExfDSLRuleUnionAll)
			? GPOS_OK
			: GPOS_FAILED;

	pxfsUnion->Release();
	pxfsUnionAll->Release();
	popUnion->Release();
	popUnionAll->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLEngineTest::EresUnittest_SubqueryRepresentationCapability
//
//	@doc:
//		Select-stage routing is classified by DSL operator semantics. Both a
//		single and a nested InSub source have the same capability; Exists shares
//		it, while ordinary Select/Agg operators do not. This prevents dispatch
//		from growing rule-shape checks as more corpus rules are admitted.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLEngineTest::EresUnittest_SubqueryRepresentationCapability()
{
	if (!CDSLOpKindTable::FHasPreUnnestRepresentation(EdslopInSubFilter) ||
		!CDSLOpKindTable::FHasPreUnnestRepresentation(EdslopExists) ||
		CDSLOpKindTable::FHasPreUnnestRepresentation(EdslopFilter) ||
		CDSLOpKindTable::FHasPreUnnestRepresentation(EdslopAgg))
	{
		return GPOS_FAILED;
	}

	return GPOS_OK;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLEngineTest::EresUnittest_ShellRegistered
//
//	@doc:
//		The Select shell is in the xform factory, has the expected id/name, and
//		is classified as an exploration xform (design §八.5).
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLEngineTest::EresUnittest_ShellRegistered()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CXformFactory *pxff = CXformFactory::Pxff();
	if (nullptr == pxff)
	{
		return GPOS_FAILED;
	}

	CXform *pxform = pxff->Pxf("CXformDSLRule_Select");
	if (nullptr == pxform ||
		CXform::ExfDSLRuleSelect != pxform->Exfid() ||
		!pxform->FExploration() || pxform->FImplementation())
	{
		return GPOS_FAILED;
	}

	// same instance is reachable by id
	if (pxform != pxff->Pxf(CXform::ExfDSLRuleSelect))
	{
		return GPOS_FAILED;
	}

	CXform *pxformInnerApply = pxff->Pxf("CXformDSLRule_JoinApply");
	if (nullptr == pxformInnerApply ||
		CXform::ExfDSLRuleJoinApply != pxformInnerApply->Exfid() ||
		!pxformInnerApply->FExploration() ||
		pxformInnerApply->FImplementation())
	{
		return GPOS_FAILED;
	}
	CPatternNode *popApplyPattern = CPatternNode::PopConvert(
		pxformInnerApply->PexprPattern()->Pop());
	if (!popApplyPattern->MatchesOperator(
			COperator::EopLogicalInnerCorrelatedApply) ||
		!popApplyPattern->MatchesOperator(
			COperator::EopLogicalLeftOuterCorrelatedApply))
	{
		return GPOS_FAILED;
	}
	CLogicalInnerApply *popInnerApply =
		GPOS_NEW(mp) CLogicalInnerApply(mp);
	CXformSet *pxfs = popInnerApply->PxfsCandidates(mp);
	BOOL fDispatched = pxfs->Get(CXform::ExfDSLRuleJoinApply);
	pxfs->Release();
	popInnerApply->Release();
	CLogicalLeftOuterApply *popLeftOuterApply =
		GPOS_NEW(mp) CLogicalLeftOuterApply(mp);
	pxfs = popLeftOuterApply->PxfsCandidates(mp);
	fDispatched =
		fDispatched && pxfs->Get(CXform::ExfDSLRuleJoinApply);
	pxfs->Release();
	popLeftOuterApply->Release();
	CLogicalInnerCorrelatedApply *popInnerCorrelated =
		GPOS_NEW(mp) CLogicalInnerCorrelatedApply(mp);
	pxfs = popInnerCorrelated->PxfsCandidates(mp);
	fDispatched = fDispatched &&
		pxfs->Get(CXform::ExfDSLRuleJoinApply);
	pxfs->Release();
	popInnerCorrelated->Release();
	CLogicalLeftOuterCorrelatedApply *popLeftOuterCorrelated =
		GPOS_NEW(mp) CLogicalLeftOuterCorrelatedApply(mp);
	pxfs = popLeftOuterCorrelated->PxfsCandidates(mp);
	fDispatched = fDispatched &&
		pxfs->Get(CXform::ExfDSLRuleJoinApply);
	pxfs->Release();
	popLeftOuterCorrelated->Release();
	if (!fDispatched)
	{
		return GPOS_FAILED;
	}

	CXform *pxformExists = pxff->Pxf("CXformDSLRule_Exists");
	if (nullptr == pxformExists)
	{
		return GPOS_FAILED;
	}
	CPatternNode *popExistsPattern = CPatternNode::PopConvert(
		pxformExists->PexprPattern()->Pop());
	CLogicalLeftSemiCorrelatedApply *popCorrelatedExists =
		GPOS_NEW(mp) CLogicalLeftSemiCorrelatedApply(mp);
	pxfs = popCorrelatedExists->PxfsCandidates(mp);
	fDispatched = popExistsPattern->MatchesOperator(
			COperator::EopLogicalLeftSemiCorrelatedApply) &&
		pxfs->Get(CXform::ExfDSLRuleExists);
	pxfs->Release();
	popCorrelatedExists->Release();
	if (!fDispatched)
	{
		return GPOS_FAILED;
	}
	CLogicalLeftAntiSemiCorrelatedApply *popCorrelatedNotExists =
		GPOS_NEW(mp) CLogicalLeftAntiSemiCorrelatedApply(mp);
	pxfs = popCorrelatedNotExists->PxfsCandidates(mp);
	CXform *pxformNotExists = pxff->Pxf("CXformDSLRule_NotExists");
	fDispatched = nullptr != pxformNotExists &&
		CPatternNode::PopConvert(pxformNotExists->PexprPattern()->Pop())
			->MatchesOperator(
				COperator::EopLogicalLeftAntiSemiCorrelatedApply) &&
		pxfs->Get(CXform::ExfDSLRuleNotExists);
	pxfs->Release();
	popCorrelatedNotExists->Release();
	if (!fDispatched)
	{
		return GPOS_FAILED;
	}

	CXform *pxformMaxOneRow = pxff->Pxf("CXformDSLRule_MaxOneRow");
	if (nullptr == pxformMaxOneRow ||
		CXform::ExfDSLRuleMaxOneRow != pxformMaxOneRow->Exfid() ||
		!pxformMaxOneRow->FExploration() || pxformMaxOneRow->FImplementation())
	{
		return GPOS_FAILED;
	}
	CLogicalMaxOneRow *popMaxOneRow = GPOS_NEW(mp) CLogicalMaxOneRow(mp);
	pxfs = popMaxOneRow->PxfsCandidates(mp);
	fDispatched = pxfs->Get(CXform::ExfDSLRuleMaxOneRow);
	pxfs->Release();
	popMaxOneRow->Release();
	if (!fDispatched)
	{
		return GPOS_FAILED;
	}

	CXform *pxformWindow = pxff->Pxf("CXformDSLRule_Window");
	if (nullptr == pxformWindow ||
		CXform::ExfDSLRuleWindow != pxformWindow->Exfid() ||
		!pxformWindow->FExploration() || pxformWindow->FImplementation())
	{
		return GPOS_FAILED;
	}
	CLogicalSequenceProject *popWindow =
		GPOS_NEW(mp) CLogicalSequenceProject(mp);
	pxfs = popWindow->PxfsCandidates(mp);
	fDispatched = pxfs->Get(CXform::ExfDSLRuleWindow);
	pxfs->Release();
	popWindow->Release();
	if (!fDispatched)
	{
		return GPOS_FAILED;
	}

	return GPOS_OK;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLEngineTest::EresUnittest_SelectDispatches
//
//	@doc:
//		The decisive dispatch proof (design §二): the scheduler routes an
//		expression to an xform iff the xform's id is in the operator's
//		PxfsCandidates() set. We build a CLogicalSelect, query its candidate
//		set, and assert ExfDSLRuleSelect is a member — so ORCA WILL hand every
//		Select group expression to our shell's Transform().
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLEngineTest::EresUnittest_SelectDispatches()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	CLogicalSelect *popSelect = GPOS_NEW(mp) CLogicalSelect(mp);
	CXformSet *pxfs = popSelect->PxfsCandidates(mp);

	GPOS_RESULT eres =
		pxfs->Get(CXform::ExfDSLRuleSelect) ? GPOS_OK : GPOS_FAILED;

	pxfs->Release();
	popSelect->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLEngineTest::EresUnittest_Bucketing
//
//	@doc:
//		The dispatch key a shell buckets on — CDSLRule::EopidSrcRoot() — is the
//		ORCA logical op of the source root. A Filter-rooted rule must bucket
//		under EopLogicalSelect (so the Select shell owns it); an InnerJoin-rooted
//		rule under EopLogicalInnerJoin.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLEngineTest::EresUnittest_Bucketing()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	// a real proven predicate-preserving rule rooted at Filter -> Select bucket
	const CHAR *szFilterRule =
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);PredicateEq(p1,p0)";
	CDSLRule *pruleFilter =
		CDSLRuleParser::PdslruleParse(mp, szFilterRule, "EQ", nullptr);
	if (nullptr == pruleFilter ||
		COperator::EopLogicalSelect != pruleFilter->EopidSrcRoot())
	{
		CRefCount::SafeRelease(pruleFilter);
		return GPOS_FAILED;
	}
	pruleFilter->Release();

	// an InnerJoin-rooted rule -> InnerJoin bucket (NOT the Select shell)
	const CHAR *szJoinRule =
		"InnerJoin<a0 a1>(Input<t0>,Input<t1>)|"
		"InnerJoin<a3 a2>(Input<t3>,Input<t2>)|"
		"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a2,a0);AttrsEq(a3,a1)";
	CDSLRule *pruleJoin =
		CDSLRuleParser::PdslruleParse(mp, szJoinRule, "EQ", nullptr);
	if (nullptr == pruleJoin ||
		COperator::EopLogicalInnerJoin != pruleJoin->EopidSrcRoot() ||
		COperator::EopLogicalSelect == pruleJoin->EopidSrcRoot())
	{
		CRefCount::SafeRelease(pruleJoin);
		return GPOS_FAILED;
	}
	pruleJoin->Release();

	// In the WeTune vocabulary bare Union means bag union (ORCA UnionAll),
	// while Union* means duplicate-eliminating union (ORCA Union).
	const CHAR *szUnionAllRule =
		"Union(Input<t0>,Input<t1>)|Union(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1)";
	CDSLRule *pruleUnionAll =
		CDSLRuleParser::PdslruleParse(mp, szUnionAllRule, "EQ", nullptr);
	if (nullptr == pruleUnionAll ||
		COperator::EopLogicalUnionAll != pruleUnionAll->EopidSrcRoot())
	{
		CRefCount::SafeRelease(pruleUnionAll);
		return GPOS_FAILED;
	}
	pruleUnionAll->Release();

	const CHAR *szUnionRule =
		"Union*(Input<t0>,Input<t1>)|Union*(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1)";
	CDSLRule *pruleUnion =
		CDSLRuleParser::PdslruleParse(mp, szUnionRule, "EQ", nullptr);
	if (nullptr == pruleUnion ||
		COperator::EopLogicalUnion != pruleUnion->EopidSrcRoot())
	{
		CRefCount::SafeRelease(pruleUnion);
		return GPOS_FAILED;
	}
	pruleUnion->Release();

	const CHAR *szLimitRule =
		"Limit<n0 n1>(SortAsc<a0>(Input<t0>))|"
		"Limit<n2 n3>(SortAsc<a1>(Input<t1>))|"
		"TableEq(t1,t0);AttrsEq(a1,a0);ScalarEq(n2,n0);"
		"ScalarEq(n3,n1)";
	CDSLRule *pruleLimit =
		CDSLRuleParser::PdslruleParse(mp, szLimitRule, "EQ", nullptr);
	if (nullptr == pruleLimit ||
		COperator::EopLogicalLimit != pruleLimit->EopidSrcRoot())
	{
		CRefCount::SafeRelease(pruleLimit);
		return GPOS_FAILED;
	}
	pruleLimit->Release();

	return GPOS_OK;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLEngineTest::EresUnittest_EmptyModel
//
//	@doc:
//		Verify empty dispatch buckets and rejection of an unbound structural
//		constraint and target.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLEngineTest::EresUnittest_EmptyModel()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	CDSLRuleEngine *peng = CDSLRuleEngine::Instance();
	if (nullptr == peng)  // created in gpopt_init
	{
		return GPOS_FAILED;
	}

	// dispatch buckets are never NULL, even for a root with no rules
	if (nullptr == peng->PdrgpruleForRoot(COperator::EopLogicalSelect) ||
		nullptr == peng->PdrgpruleForRoot(COperator::EopLogicalGet))
	{
		return GPOS_FAILED;
	}

	const CHAR *szRule =
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"AttrsSub(a0,t0);TableEq(t1,t0);AttrsEq(a1,a0);PredicateEq(p1,p0)";
	CDSLRule *prule = CDSLRuleParser::PdslruleParse(mp, szRule, "EQ", nullptr);
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	GPOS_RESULT eres = GPOS_OK;

	if (0 != pmodel->Size() ||
		CDSLConstraintChecker(mp).FCheck(prule, pmodel) ||
		nullptr != CDSLInstantiator(mp).PexprInstantiate(prule, pmodel))
	{
		eres = GPOS_FAILED;
	}

	pmodel->Release();
	prule->Release();

	return eres;
}

// EOF
