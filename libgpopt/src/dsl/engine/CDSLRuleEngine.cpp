//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRuleEngine.cpp
//
//	@doc:
//		Implementation of the shared rule engine (see CDSLRuleEngine.h).
//		Rule loading, candidate dispatch and CBO admission.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLRuleEngine.h"

#include "CDSLRuleTrace.h"

#include <cstdio>

#include "gpos/common/CAutoRef.h"
#include "gpos/common/CWallClock.h"
#include "gpos/memory/CMemoryPoolManager.h"
#include "gpos/string/CWStringDynamic.h"

#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLPolicy.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/operators/CLogical.h"
#include "gpopt/search/CGroup.h"
#include "gpopt/search/CGroupExpression.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

namespace
{
// A DSL target is inserted into the source expression's Memo group. Reused
// target subtrees may already belong to the Memo; none may depend on that
// source group, otherwise insertion would add a relational back-edge and
// deadlock exploration/implementation job queues. Fresh target nodes are
// traversed until their memo-bound frontier is reached.
BOOL
FTargetDependsOnGroup(CMemoryPool *mp, CExpression *pexpr,
					  CGroup *pgroupTarget)
{
	if (nullptr != pexpr->Pgexpr())
	{
		return CGroup::FReachable(mp, pexpr->Pgexpr()->Pgroup(),
							  pgroupTarget);
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		if (FTargetDependsOnGroup(mp, (*pexpr)[ul], pgroupTarget))
		{
			return true;
		}
	}
	return false;
}
}  // namespace

// global instance
CDSLRuleEngine *CDSLRuleEngine::m_instance = nullptr;

CDSLRuleEngine::CDSLRuleEngine(CMemoryPool *mp, CDSLRuleArray *rules)
	: m_mp(mp),
	  m_pdrgprule(nullptr == rules ? GPOS_NEW(mp) CDSLRuleArray(mp) : rules),
	  m_phmRuleToId(GPOS_NEW(mp) CDSLRuleToIdMap(mp)),
	  m_pdrgpruleEmpty(GPOS_NEW(mp) CDSLRuleArray(mp))
{
	for (ULONG i = 0; i < m_pdrgprule->Size(); ++i)
	{
		CDSLRule *rule = (*m_pdrgprule)[i];
		const ULONG id = 0 == rule->UlSourceLine() ? i + 1 : rule->UlSourceLine();
		const BOOL inserted = m_phmRuleToId->Insert(rule, GPOS_NEW(mp) ULONG(id));
		GPOS_ASSERT(inserted);
		(void) inserted;
		IndexRule(rule, i);
	}
}

CDSLRuleEngine::~CDSLRuleEngine()
{
	for (auto *index : m_indexes)
		GPOS_DELETE(index);
	m_phmRuleToId->Release();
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
			// Scalar single-row subqueries in a predicate can lower to InnerApply.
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

//---------------------------------------------------------------------------
//	@function:
//		CDSLRuleEngine::Shutdown
//---------------------------------------------------------------------------
void
CDSLRuleEngine::Shutdown()
{
	CDSLRuleEngine *pengine = m_instance;
	if (nullptr == pengine)
	{
		return;
	}

	CMemoryPool *mp = pengine->m_mp;
	m_instance = nullptr;
	GPOS_DELETE(pengine);
	CMemoryPoolManager::Destroy(mp);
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
	if (nullptr == snapshot)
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
		if (nullptr != snapshot)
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
	ULONG *pulId = m_phmRuleToId->Find(const_cast<CDSLRule *>(prule));
	return nullptr == pulId ? 0 : *pulId;
}

CExpression *
CDSLRuleEngine::PexprApply(CMemoryPool *mp, const CDSLRule *prule,
						   CExpression *pexpr) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pexpr);

	// Rule identity also keys query-level budgets, so it must remain stable even
	// when trace emission is disabled.
	const ULONG ulRuleId = UlRuleId(prule);
	COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
	const SDSLRulePolicy *policy = nullptr == poctxt->PdslPolicySnapshot()
		? nullptr
		: poctxt->PdslPolicySnapshot()->Ppolicy(prule);
	if (nullptr != policy &&
		(!policy->m_fEnabled || EdslplacementCBO != policy->m_edslplacement))
	{
		return nullptr;
	}
	const ULONG ulNodeId = nullptr == pexpr->Pgexpr()
		? gpos::ulong_max
		: pexpr->Pgexpr()->Pgroup()->Id();
	if (poctxt->FDSLAlternativeBudgetExhausted(ulRuleId, policy, ulNodeId))
	{
		// This binding was deliberately not inspected. Keep it distinct from
		// budget_exhausted, which follows a complete source match and target build.
		TraceDSLRule(mp, ulRuleId, EdsltraceBudgetSkipped, prule, nullptr,
					 pexpr, nullptr);
		return nullptr;
	}
	CDSLRewriteDecision *pdecision = PdecisionEvaluate(mp, prule, pexpr);
	CDSLModel *pmodel = pdecision->Pmodel();
	CExpression *pexprTgt = pdecision->PexprTarget();
	const ULONG ulMatchUs = pdecision->UlMatchUs();
	const ULONG ulConstraintUs = pdecision->UlConstraintUs();
	const ULONG ulInstantiateUs = pdecision->UlInstantiateUs();
	if (EdsldecisionMatchRejected == pdecision->Status())
	{
		TraceDSLRule(mp, ulRuleId, EdsltraceMatchRejected, prule, pmodel, pexpr,
					 nullptr, nullptr, gpos::ulong_max, ulMatchUs, 0, 0, pdecision);
		GPOS_DELETE(pdecision);
		return nullptr;
	}
	if (EdsldecisionConstraintRejected == pdecision->Status())
	{
		TraceDSLRule(mp, ulRuleId, EdsltraceConstraintRejected, prule, pmodel,
					 pexpr, nullptr, pdecision->PconFailed(),
					 pdecision->UlFailedConstraint(), ulMatchUs, ulConstraintUs, 0, pdecision);
		GPOS_DELETE(pdecision);
		return nullptr;
	}
	if (EdsldecisionDuplicate == pdecision->Status())
	{
		// A representational adapter can rebuild a rule's target into the exact
		// source tree (for example when an output-column Project must remain over
		// a collapsed dedup layer). Re-inserting it cannot add an alternative and
		// may repeatedly fire as native xforms enumerate equivalent children.
		TraceDSLRule(mp, ulRuleId, EdsltraceDuplicate, prule, pmodel, pexpr,
					 pexprTgt, nullptr, gpos::ulong_max, ulMatchUs,
					 ulConstraintUs, ulInstantiateUs, pdecision);
		GPOS_DELETE(pdecision);
		return nullptr;
	}
	BOOL missingOutputs = false;
	if (EdsldecisionReady == pdecision->Status() && prule->FUsesTypedBindings())
	{
		// Preserve actual outputs belonging to the Memo interface: cached group
		// columns can survive pruning, and alternatives can add pass-through columns.
		// Children retain their memo interfaces; physical required-column checks
		// still decide which alternatives can serve each optimization context.
		CExpressionHandle handle(mp);
		handle.Attach(pexpr);
		CColRefSet *outputs = CLogical::PopConvert(pexpr->Pop())->DeriveOutputColumns(mp, handle);
		const CColRefSet *memoOutputs = nullptr == pexpr->Pgexpr()
			? nullptr : pexpr->DeriveOutputColumns();
		const auto *source = prule->PfragSrc()->PopRoot();
		const auto *target = prule->PfragTgt()->PopRoot();
		const BOOL distinctRows = nullptr != memoOutputs &&
			EdslopProj == source->Edslop() && source->FDistinct() &&
			EdslopProj == target->Edslop() && target->FDistinct();
		CColRefSetIter iter(*outputs);
		while (iter.Advance())
		{
			CColRef *col = iter.Pcr();
			// Get exposes implicit storage columns even when SQL never refers
			// to them. Translation leaves these EUnknown (GetUsage() normally
			// treats system columns as used). They are not DSL row attributes.
			// Explicit system-column references and every ordinary column,
			// including unused Project outputs, still require preservation.
			const BOOL visible = nullptr == memoOutputs || memoOutputs->FMember(col);
			const BOOL emitted = pexprTgt->DeriveOutputColumns()->FMember(col);
			// A root DISTINCT may consume private grouping keys, but its SELECT
			// list can expose only the group's visible source columns.
			if (CDSLColumnDomain::FObservable(col) &&
				((visible && !emitted) || (distinctRows && !visible && emitted)))
			{
				missingOutputs = true;
				break;
			}
		}
		outputs->Release();
	}
	if (EdsldecisionReady == pdecision->Status() &&
		(missingOutputs ||
		 (nullptr != pexpr->Pgexpr() &&
		  FTargetDependsOnGroup(mp, pexprTgt, pexpr->Pgexpr()->Pgroup()))))
	{
		// This is a valid algebraic result but not a legal Cascades insertion
		// if an exact binding loses source outputs in the Memo interface, or
		// reuses an ancestor of that group.
		// ponytail: legacy compatibility views retain their existing schema
		// contract until migrated to exact bindings. RBO checks its whole tree.
		if (GPOS_FTRACE(EopttracePrintDSLRule))
		{
			GPOS_TRACE_FORMAT(
				"DSL_INSTANTIATE_TRACE rule_hash=%s status=rejected reason=%s",
				prule->SzIdentity(),
				missingOutputs ? "missing_source_operator_outputs" : "target_depends_on_source_group");
		}
		TraceDSLRule(mp, ulRuleId, EdsltraceInstantiateRejected, prule, pmodel,
					 pexpr, pexprTgt, nullptr, gpos::ulong_max, ulMatchUs,
					 ulConstraintUs, ulInstantiateUs, pdecision);
		GPOS_DELETE(pdecision);
		return nullptr;
	}
	if (EdsldecisionReady == pdecision->Status() &&
		!poctxt->FReserveDSLAlternative(ulRuleId, policy, ulNodeId))
	{
		TraceDSLRule(mp, ulRuleId, EdsltraceBudgetExhausted, prule, pmodel,
					 pexpr, pexprTgt, nullptr, gpos::ulong_max, ulMatchUs,
					 ulConstraintUs, ulInstantiateUs, pdecision);
		GPOS_DELETE(pdecision);
		return nullptr;
	}
	const BOOL fReady = EdsldecisionReady == pdecision->Status();
	TraceDSLRule(mp, ulRuleId,
				 EdsldecisionInstantiateRejected == pdecision->Status()
					 ? EdsltraceInstantiateRejected
					 : EdsltraceApplied,
				 prule,
				 pmodel, pexpr, pexprTgt, nullptr, gpos::ulong_max, ulMatchUs,
				 ulConstraintUs, ulInstantiateUs, pdecision);
	CExpression *pexprResult = pdecision->PexprDetachTarget();
	if (fReady && GPOS_FTRACE(EopttracePrintDSLRule))
	{
		poctxt->RegisterDSLPendingAlternative(
			pexprResult, prule, pdecision->TargetInputOrigins());
	}
	GPOS_DELETE(pdecision);
	return pexprResult;
}
