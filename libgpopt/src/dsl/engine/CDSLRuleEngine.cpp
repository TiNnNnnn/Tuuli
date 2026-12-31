//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRuleEngine.cpp
//
//	@doc:
//		Implementation of the shared rule engine (see CDSLRuleEngine.h).
//		Rule loading and candidate dispatch.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "../ir/CDSLAggSymbols.h"

#include <cstdio>

#include "gpos/common/CAutoRef.h"
#include "gpos/common/CWallClock.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/memory/CMemoryPoolManager.h"
#include "gpos/string/CWStringDynamic.h"

#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLPolicy.h"
#include "gpopt/base/COptCtxt.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

// global instance
CDSLRuleEngine *CDSLRuleEngine::m_instance = nullptr;
CDSLRuleEngine *CDSLRuleEngine::m_catalog = nullptr;

struct CDSLRuleEngine::SCachedPolicy
{
	std::string text;
	CDSLPolicySnapshot snapshot;
};

std::shared_ptr<const CDSLPolicySnapshot>
CDSLRuleEngine::ResolvePolicy(CMemoryPool *mp, std::string text, CWStringDynamic *errors)
{
	// Compare the actual bytes on every optimization, including same-path edits.
	auto entry = std::atomic_load(&m_lastPolicy);
	if (!entry || entry->text != text)
	{
		CAutoRef<CDSLPolicy> policy(CDSLPolicyLoader::PpolicyLoadBuffer(mp, text.c_str(), errors));
		if (!policy.Value())
			return nullptr;
		CAutoP<CDSLPolicySnapshot> compiled(
			CDSLPolicySnapshot::PsnapshotCompile(mp, m_pdrgprule, policy.Value(), errors));
		if (!compiled.Value())
			return nullptr;
		// Only value containers and library rule pointers outlive the query pool.
		entry = std::make_shared<SCachedPolicy>(SCachedPolicy{std::move(text), std::move(*compiled)});
		std::atomic_store(&m_lastPolicy, entry);
	}
	return {entry, &entry->snapshot};
}

CDSLRuleEngine::CDSLRuleEngine(CMemoryPool *mp, CDSLRuleArray *rules)
	: m_mp(mp),
	  m_pdrgprule(nullptr == rules ? GPOS_NEW(mp) CDSLRuleArray(mp) : rules),
	  m_defaultPolicy(CDSLPolicySnapshot::PsnapshotCompile(mp, m_pdrgprule, nullptr, nullptr)),
	  m_pdrgpruleEmpty(GPOS_NEW(mp) CDSLRuleArray(mp))
{
	for (ULONG i = 0; i < m_pdrgprule->Size(); ++i)
		IndexRule((*m_pdrgprule)[i], i);
}

CDSLRuleEngine::~CDSLRuleEngine()
{
	for (auto *index : m_indexes)
		GPOS_DELETE(index);
	GPOS_DELETE(m_defaultPolicy);
	m_pdrgprule->Release();
	m_pdrgpruleEmpty->Release();
}

// Index alternative ORCA representations of the same source. The matcher
// validates each view before the rule can fire.
void
CDSLRuleEngine::IndexRule(CDSLRule *rule, ULONG ordinal)
{
	auto route = [&](COperator::EOperatorId root) {
		auto *&index = m_indexes[root];
		if (nullptr == index)
			index = GPOS_NEW(m_mp) CDSLRulePrefixIndex(m_mp);
		index->Insert(rule, ordinal, root);
	};

	const auto *source = rule->PfragSrc()->PopRoot();
	route(rule->EopidSrcRoot());
	if (CDSLOpKindTable::FHasPreUnnestRepresentation(source->Edslop()))
		route(COperator::EopLogicalSelect);

	switch (source->Edslop())
	{
		case EdslopAgg:
			route(COperator::EopLogicalSelect);  // HAVING above GbAgg
			break;
		case EdslopProj:
			if (source->FDistinct())
			{
				route(COperator::EopLogicalGbAggDeduplicate);
				break;
			}
			m_hasOrdinaryProj = true;
			// Select(TRUE) can carry an identity projection after dedup removal.
			route(COperator::EopLogicalSelect);
			if (1 == source->UlChildren() && EdslopInSubFilter == (*source)[0]->Edslop())
				route(COperator::EopLogicalLeftSemiJoin);
			break;
		case EdslopUnion:
			if (source->FDistinct())
				route(COperator::EopLogicalGbAgg);  // dedup over Union All
			break;
		case EdslopExists:
			route(COperator::EopLogicalLeftSemiJoin);
			break;
		case EdslopSemiApply:
			route(COperator::EopLogicalLeftSemiCorrelatedApply);
			route(COperator::EopLogicalLeftSemiApplyIn);
			route(COperator::EopLogicalLeftSemiCorrelatedApplyIn);
			break;
		case EdslopAntiApply:
			route(COperator::EopLogicalLeftAntiSemiCorrelatedApply);
			break;
		case EdslopAny:
			route(COperator::EopLogicalLeftSemiCorrelatedApplyIn);
			break;
		case EdslopAntiApplyNotIn:
		case EdslopAll:
			route(COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn);
			break;
		case EdslopInnerApply:
			// Only the compatibility matcher lowers a Select into an Apply view.
			if (!rule->FUsesTypedBindings())
				route(COperator::EopLogicalSelect);
			route(COperator::EopLogicalInnerCorrelatedApply);
			break;
		case EdslopLeftOuterApply:
			route(COperator::EopLogicalLeftOuterCorrelatedApply);
			break;
		case EdslopInSubFilter:
			// Correlated EXISTS equalities can lower to either Apply or semi join.
			route(COperator::EopLogicalLeftSemiApply);
			route(COperator::EopLogicalLeftSemiJoin);
			if (2 == source->UlChildren() && EdslopInnerJoin == (*source)[0]->Edslop())
				route(COperator::EopLogicalInnerJoin);
			break;
		case EdslopFilter:
			// Pushdown may move a filter chain into a join input before exploration.
			while (EdslopFilter == source->Edslop() && 1 == source->UlChildren())
				source = (*source)[0];
			if (EdslopInnerJoin == source->Edslop() || EdslopInput == source->Edslop())
				route(COperator::EopLogicalInnerJoin);
			if (EdslopInnerJoin == source->Edslop())
			{
				route(COperator::EopLogicalLeftSemiApplyIn);
				route(COperator::EopLogicalLeftSemiJoin);
			}
			break;
		default:
			break;
	}
}

void
CDSLRuleEngine::Init(const CHAR *szPath, EDslSyntax syntax)
{
	if (nullptr != m_instance)
	{
		// idempotent
		return;
	}

	CMemoryPool *mp = CMemoryPoolManager::CreateMemoryPool();
	CDSLRuleArray *rules = nullptr;

	if (nullptr != szPath)
	{
		CDSLRuleLoader::SLoadStats stats;
		CWStringDynamic strErrs(mp);
		rules = CDSLRuleLoader::PdrgpdslruleLoadFile(
			mp, szPath, true /*fEqOnly*/, &stats, &strErrs, syntax);

		if (0 != strErrs.Length())
			std::fprintf(stderr, "pg_orca: DSL rule library %s: %ls\n", szPath, strErrs.GetBuffer());
	}

	m_instance = GPOS_NEW(mp) CDSLRuleEngine(mp, rules);
}

// Compare resolved bindings, preserving argument order and repeated inputs.
static BOOL
FSameValue(const CDSLRule *rule, const CDSLSymbol *src, const CDSLSymbol *dst)
{
	dst = rule->PsymBindingOrigin(dst);
	if (src == dst) return true;
	const auto *lhs = rule->Pexprdefs()->Pdef(src);
	const auto *rhs = rule->Pexprdefs()->Pdef(dst);
	if (!lhs || !rhs || lhs->Edslexpr() != rhs->Edslexpr() || lhs->Arity() != rhs->Arity())
		return false;
	for (ULONG i = 0; i < lhs->Arity(); ++i)
		if (!FSameValue(rule, lhs->PsymOperand(i), rhs->PsymOperand(i))) return false;
	return true;
}

static BOOL
FSameTemplate(const CDSLRule *rule, const CDSLOp *src, const CDSLOp *dst)
{
	if (src->Edslop() != dst->Edslop() || src->FDistinct() != dst->FDistinct() ||
		src->Edslsort() != dst->Edslsort() || src->Edslaggfunc() != dst->Edslaggfunc() ||
		src->UlChildren() != dst->UlChildren() ||
		src->Pdrgpsym()->Size() != dst->Pdrgpsym()->Size()) return false;
	for (ULONG i = 0; i < src->Pdrgpsym()->Size(); ++i)
		if (!FSameValue(rule, (*src->Pdrgpsym())[i], (*dst->Pdrgpsym())[i])) return false;
	// Minimal grouping changes the generated grouping keys even on an unchanged tree.
	dslir::SAggSymbols agg;
	if (dslir::SAggSymbols::FRead(src, &agg) &&
		dslir::FRequestsMinimalGrouping(rule, agg.group, agg.schema)) return false;
	if (src->Edslop() == EdslopProj && src->FDistinct() && src->Pdrgpsym()->Size() == 2 &&
		dslir::FRequestsMinimalGrouping(rule, (*src->Pdrgpsym())[0], (*src->Pdrgpsym())[1])) return false;
	for (ULONG i = 0; i < src->UlChildren(); ++i)
		if (!FSameTemplate(rule, (*src)[i], (*dst)[i])) return false;
	return true;
}

BOOL
CDSLRuleEngine::FLoadCatalog(const CHAR *text, std::string *identity, CHAR *error, size_t capacity)
{
	if (!text)
	{
		Destroy(m_catalog);
		return true;
	}
	if (!identity && m_catalog && m_catalog->m_catalogText == text)
		return true;

	// Validation runs before GPOS creates an optimizer task.
	CAutoMemoryPool pool(CAutoMemoryPool::ElcStrict);
	CMemoryPool *mp = pool.Pmp();
	CWStringDynamic errors(mp);
	CDSLRuleLoader::SLoadStats stats;
	CAutoRef<CDSLRuleArray> rules(CDSLRuleLoader::PdrgpdslruleLoadBuffer(
		mp, text, true, &stats, &errors, EDslSyntax::V2));
	if (!rules.Value() || stats.ul_failed || stats.ul_skipped ||
		(identity && stats.ul_admitted != 1))
	{
		std::snprintf(error, capacity, "%ls", errors.GetBuffer());
		return false;
	}
	if (identity)
	{
		const auto *rule = (*rules.Value())[0];
		if (!FSameTemplate(rule, rule->PfragSrc()->PopRoot(), rule->PfragTgt()->PopRoot()))
		{
			*identity = rule->SzIdentity();
			return true;
		}
		std::snprintf(error, capacity, "source and target are identical after resolving symbol bindings");
		return false;
	}

	// Publish only after all rules, indexes and the default policy are ready.
	CAutoP<CDSLRuleEngine> next(GPOS_NEW(mp) CDSLRuleEngine(mp, rules.Reset()));
	next->m_catalogText = text;
	Destroy(m_catalog);
	m_catalog = next.Reset();
	pool.Detach();
	return true;
}

void
CDSLRuleEngine::Destroy(CDSLRuleEngine *&engine)
{
	if (!engine)
		return;
	CMemoryPool *mp = engine->m_mp;
	GPOS_DELETE(engine);
	engine = nullptr;
	CMemoryPoolManager::Destroy(mp);
}

void
CDSLRuleEngine::Shutdown()
{
	Destroy(m_catalog);
	Destroy(m_instance);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLRuleEngine::PdrgpruleForRoot
//---------------------------------------------------------------------------
const CDSLRuleArray *
CDSLRuleEngine::PdrgpruleForRoot(COperator::EOperatorId eopid) const
{
	const auto *index = Pindex(eopid);
	return nullptr == index ? m_pdrgpruleEmpty : index->Rules();
}

BOOL
CDSLRuleEngine::FHasEnabledCBORuleForRoot(COperator::EOperatorId eopid) const
{
	const CDSLRuleArray *rules = PdrgpruleForRoot(eopid);
	if (0 == rules->Size())
	{
		return false;
	}

	COptCtxt *opt_ctxt = COptCtxt::PoctxtFromTLS();
	const CDSLPolicySnapshot *snapshot = nullptr == opt_ctxt
		? nullptr
		: opt_ctxt->PdslPolicySnapshot();
	if (nullptr == snapshot || !snapshot->FExplicitPolicy())
	{
		return true;
	}

	for (ULONG rule = 0; rule < rules->Size(); ++rule)
	{
		const SDSLRulePolicy *policy = snapshot->Ppolicy((*rules)[rule]);
		if (nullptr != policy && policy->m_fEnabled &&
			EdslplacementCBO == policy->m_edslplacement)
		{
			return true;
		}
	}
	return false;
}

CDSLRuleArray *
CDSLRuleEngine::PdrgpruleCandidates(CMemoryPool *mp,
									COperator::EOperatorId eopid,
									CExpression *pexpr,
									BOOL fFilterCBO) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pexpr);
	const auto *pindex = Pindex(eopid);
	if (nullptr == pindex)
	{
		return GPOS_NEW(mp) CDSLRuleArray(mp);
	}
	const BOOL fTrace = GPOS_FTRACE(EopttracePrintDSLRule);
	CWallClock timer(fTrace);
	CAutoRef<CDSLRuleArray> candidates(pindex->PdrgpruleCandidates(mp, pexpr));
	if (fFilterCBO && 0 < candidates->Size())
	{
		auto *context = COptCtxt::PoctxtFromTLS();
		const auto *snapshot = nullptr == context ? nullptr : context->PdslPolicySnapshot();
		if (nullptr != snapshot && snapshot->FExplicitPolicy())
			snapshot->FilterCBOCandidates(candidates.Value());
	}
	if (fTrace)
	{
		COptCtxt *context = COptCtxt::PoctxtFromTLS();
		context->RecordDSLCandidateTiming(timer.ElapsedUS(), candidates->Size());
		if (fFilterCBO)
			context->TraceDSLRouteInput(pexpr, candidates->Size());
	}
	return candidates.Reset();
}

CExpressionArray *
CDSLRuleEngine::PdrgpexprBindings(CMemoryPool *mp,
								  COperator::EOperatorId eopid,
								  CGroupExpression *pgexprRoot) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pgexprRoot);
	const auto *pindex = Pindex(eopid);
	if (nullptr == pindex)
	{
		return GPOS_NEW(mp) CExpressionArray(mp);
	}
	const BOOL fTrace = GPOS_FTRACE(EopttracePrintDSLRule);
	CWallClock timer(fTrace);
	CExpressionArray *pdrgpexpr =
		pindex->PdrgpexprBindings(mp, pgexprRoot);
	if (fTrace)
	{
		COptCtxt::PoctxtFromTLS()->RecordDSLBindingTiming(
			timer.ElapsedUS(), pdrgpexpr->Size());
	}
	return pdrgpexpr;
}

ULONG
CDSLRuleEngine::UlRuleId(const CDSLRule *prule) const
{
	GPOS_ASSERT(nullptr != prule);
	const auto *policy = m_defaultPolicy->Ppolicy(prule);
	return policy ? policy->m_ulRuleId : 0;
}
