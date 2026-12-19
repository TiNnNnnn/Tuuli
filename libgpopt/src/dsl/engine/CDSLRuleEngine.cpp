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

//---------------------------------------------------------------------------
//	@function:
//		CDSLRuleEngine::CDSLRuleEngine
//---------------------------------------------------------------------------
CDSLRuleEngine::CDSLRuleEngine(CMemoryPool *mp)
	: m_mp(mp),
	  m_pdrgprule(nullptr),
	  m_phmOpidToRules(nullptr),
	  m_phmOpidToPrefixIndex(nullptr),
	  m_phmRuleToId(nullptr),
	  m_pdrgpruleEmpty(nullptr)
{
	GPOS_ASSERT(nullptr != mp);
	m_pdrgprule = GPOS_NEW(mp) CDSLRuleArray(mp);
	m_phmOpidToRules = GPOS_NEW(mp) COperatorIdToRuleArrayMap(mp);
	m_phmOpidToPrefixIndex =
		GPOS_NEW(mp) COperatorIdToRulePrefixIndexMap(mp);
	m_phmRuleToId = GPOS_NEW(mp) CDSLRuleToIdMap(mp);
	m_pdrgpruleEmpty = GPOS_NEW(mp) CDSLRuleArray(mp);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLRuleEngine::~CDSLRuleEngine
//---------------------------------------------------------------------------
CDSLRuleEngine::~CDSLRuleEngine()
{
	m_phmOpidToRules->Release();
	m_phmOpidToPrefixIndex->Release();
	m_phmRuleToId->Release();
	m_pdrgprule->Release();
	m_pdrgpruleEmpty->Release();
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLRuleEngine::BucketByRoot
//
//	@doc:
//		Group the loaded library by each rule's source-root EOperatorId. Each
//		bucket AddRef's the rules it lists (the master m_pdrgprule keeps the
//		other ref).
//---------------------------------------------------------------------------
void
CDSLRuleEngine::BucketByRoot()
{
	const ULONG ulRules = m_pdrgprule->Size();
	for (ULONG ul = 0; ul < ulRules; ul++)
	{
		CDSLRule *prule = (*m_pdrgprule)[ul];
		ULONG rgulOpid[8] = {(ULONG) prule->EopidSrcRoot()};
		ULONG ulBuckets = 1;
		// HAVING is Select(GbAgg,predicate) in ORCA, while the DSL source root
		// remains Agg. Route Agg-rooted rules to both physical expression shapes.
		if (EdslopAgg == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] = (ULONG) COperator::EopLogicalSelect;
		}
		// Proj* is the DSL's logical duplicate-elimination operator. ORCA uses
		// both a regular GbAgg and the semi-join-specific GbAggDeduplicate for
		// that same shape, so route the template to both operator families.
		if (EdslopProj == prule->PfragSrc()->PopRoot()->Edslop() &&
			prule->PfragSrc()->PopRoot()->FDistinct())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalGbAggDeduplicate;
		}
		// A canonical Union* source is represented by ORCA as a pure global
		// GbAgg over UnionAll. The union matcher verifies the exact full-row
		// dedup shape before exposing that view.
		if (EdslopUnion == prule->PfragSrc()->PopRoot()->Edslop() &&
			prule->PfragSrc()->PopRoot()->FDistinct())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalGbAgg;
		}
		// Before CXformSelect2Apply runs, a DSL Exists source is rooted at an
		// ORCA Select whose scalar predicate is CScalarSubqueryExists. Put it in
		// the Select bucket so the DSL can perform the unnesting independently.
		if (EdslopExists == prule->PfragSrc()->PopRoot()->Edslop() ||
			EdslopNotExists == prule->PfragSrc()->PopRoot()->Edslop() ||
			EdslopAny == prule->PfragSrc()->PopRoot()->Edslop() ||
			EdslopAll == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] = (ULONG) COperator::EopLogicalSelect;
		}
		if (EdslopExists == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftSemiJoin;
		}
		// LeftSemiApplyIn is the IN/ANY-tagged subclass of LeftSemiApply. Once
		// represented as a relational semi apply, both have the same positive
		// row-existence semantics; keep one DSL operator and one proved rule.
		if (EdslopSemiApply == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftSemiCorrelatedApply;
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftSemiApplyIn;
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftSemiCorrelatedApplyIn;
		}
		if (EdslopAntiApply == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftAntiSemiCorrelatedApply;
		}
		if (EdslopAny == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftSemiCorrelatedApplyIn;
		}
		// Filtering-context NOT IN is represented by the correlated carrier even
		// though its DSL semantics are the same AntiApplyNotIn operator.
		if (EdslopAntiApplyNotIn ==
			prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] = (ULONG)
				COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn;
		}
		if (EdslopAll == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn;
		}
		// A scalar single-row subquery in a Select predicate lowers to an
		// InnerApply. The matcher exposes that representation through the shared
		// subquery handler, while the proved InnerApply rule remains the policy
		// owner of whether the lowering is admitted.
		if (EdslopInnerApply ==
			prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalSelect;
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalInnerCorrelatedApply;
		}
		if (EdslopLeftOuterApply ==
			prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftOuterCorrelatedApply;
		}
		if (EdslopInSubFilter == prule->PfragSrc()->PopRoot()->Edslop())
		{
			rgulOpid[ulBuckets++] = (ULONG) COperator::EopLogicalSelect;
			// WeTune may canonicalize a correlated EXISTS equality to InSubFilter,
			// while native ORCA unnests it as LeftSemiApply. Route the data rule to
			// that shell as well; the matcher still performs the full shape check.
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftSemiApply;
			// A decorrelated IN/EXISTS equality is represented as a logical
			// semi join. The InSub matcher validates the single-column equality
			// before exposing this post-unnest representation to a data rule.
			rgulOpid[ulBuckets++] =
				(ULONG) COperator::EopLogicalLeftSemiJoin;
			// Inner-join predicate pushdown may place the ApplyIn in one join
			// input. The InSub matcher reconstructs and validates the original
			// InSub(InnerJoin(...), ...) view without changing the memo tree.
			if (2 == prule->PfragSrc()->PopRoot()->UlChildren() &&
				EdslopInnerJoin ==
					(*prule->PfragSrc()->PopRoot())[0]->Edslop())
			{
				rgulOpid[ulBuckets++] =
					(ULONG) COperator::EopLogicalInnerJoin;
			}
		}
		// Dropping a redundant Proj* uses Select(child, TRUE) as a memo-safe
		// identity-Proj marker. Route ordinary Proj-rooted rules to Select as well
		// so a later DSL rule can consume the generated alternative. The Proj
		// matcher accepts only TRUE over a pure, unsplit dedup GbAgg.
		if (EdslopProj == prule->PfragSrc()->PopRoot()->Edslop() &&
			!prule->PfragSrc()->PopRoot()->FDistinct())
		{
			rgulOpid[ulBuckets++] = (ULONG) COperator::EopLogicalSelect;
			const CDSLOp *popProj = prule->PfragSrc()->PopRoot();
			if (1 == popProj->UlChildren() &&
				EdslopInSubFilter == (*popProj)[0]->Edslop())
			{
				// A proved Proj(InSub(...)) rule also applies at ORCA's
				// decorrelated semi-join group, where required columns carry the
				// identity projection and no CLogicalProject node exists. Keep the
				// view at this exact representation boundary; pre-unnest Select and
				// Apply shapes retain their real Project ancestor.
				rgulOpid[ulBuckets++] =
					(ULONG) COperator::EopLogicalLeftSemiJoin;
			}
		}
		// Inner-join predicate pushdown changes Filter(InnerJoin(...)) into
		// InnerJoin(..., Select(...), ...) before DSL exploration. Route such
		// rules to the InnerJoin shell as well; the Filter matcher performs the
		// full, constraint-guided representation check.
		if (EdslopFilter == prule->PfragSrc()->PopRoot()->Edslop())
		{
			const CDSLOp *popBase = prule->PfragSrc()->PopRoot();
			while (EdslopFilter == popBase->Edslop() &&
				   1 == popBase->UlChildren())
			{
				popBase = (*popBase)[0];
			}
			if (EdslopInnerJoin == popBase->Edslop())
			{
				rgulOpid[ulBuckets++] =
					(ULONG) COperator::EopLogicalInnerJoin;
				// WeTune models IN/EXISTS nodes as members of the Filter chain.
				// Route the post-unnest carriers to the same Filter matcher.
				rgulOpid[ulBuckets++] =
					(ULONG) COperator::EopLogicalLeftSemiApplyIn;
				rgulOpid[ulBuckets++] =
					(ULONG) COperator::EopLogicalLeftSemiJoin;
			}
			if (EdslopInput == popBase->Edslop())
			{
				// Route by the source view, not the target operator: a subquery ON
				// predicate may first need ordinary Filter decomposition before
				// Apply lowering. The matcher still validates the exact join view.
				rgulOpid[ulBuckets++] =
					(ULONG) COperator::EopLogicalInnerJoin;
			}
		}

		for (ULONG ulBucket = 0; ulBucket < ulBuckets; ulBucket++)
		{
			const ULONG ulOpid = rgulOpid[ulBucket];
			CDSLRuleArray *pdrgpruleBucket =
				m_phmOpidToRules->Find(&ulOpid);
			if (nullptr == pdrgpruleBucket)
			{
				pdrgpruleBucket = GPOS_NEW(m_mp) CDSLRuleArray(m_mp);
				ULONG *pulKey = GPOS_NEW(m_mp) ULONG(ulOpid);
				BOOL fInserted =
					m_phmOpidToRules->Insert(pulKey, pdrgpruleBucket);
				GPOS_ASSERT(fInserted);
				(void) fInserted;

				CDSLRulePrefixIndex *pindex =
					GPOS_NEW(m_mp) CDSLRulePrefixIndex(m_mp);
				ULONG *pulIndexKey = GPOS_NEW(m_mp) ULONG(ulOpid);
				fInserted =
					m_phmOpidToPrefixIndex->Insert(pulIndexKey, pindex);
				GPOS_ASSERT(fInserted);
				(void) fInserted;
			}

			prule->AddRef();
			pdrgpruleBucket->Append(prule);
			CDSLRulePrefixIndex *pindex =
				m_phmOpidToPrefixIndex->Find(&ulOpid);
			GPOS_ASSERT(nullptr != pindex);
			pindex->Insert(prule, ul, (COperator::EOperatorId) ulOpid);
		}
	}
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLRuleEngine::Init
//
//	@doc:
//		Create the global instance and load the rule library. Missing/empty file
//		=> an empty engine (shells no-op), which is the safe default for phase 1.
//---------------------------------------------------------------------------
void
CDSLRuleEngine::Init(const CHAR *szPath, EDslSyntax syntax)
{
	if (nullptr != m_instance)
	{
		// idempotent
		return;
	}

	CMemoryPool *mp = CMemoryPoolManager::CreateMemoryPool();
	CDSLRuleEngine *pengine = GPOS_NEW(mp) CDSLRuleEngine(mp);

	if (nullptr != szPath)
	{
		CDSLRuleLoader::SLoadStats stats;
		CWStringDynamic strErrs(mp);
		//TODO: load the rule from postgresql sytem table instead of from static file.
		CDSLRuleArray *pdrgprule = CDSLRuleLoader::PdrgpdslruleLoadFile(
			mp, szPath, true /*fEqOnly*/, &stats, &strErrs, syntax);

		if (0 != strErrs.Length())
			std::fprintf(stderr, "pg_orca: DSL rule library %s: %ls\n", szPath, strErrs.GetBuffer());
		if (nullptr != pdrgprule)
		{
			// move the loaded rules into the engine-owned array
			const ULONG ulLoaded = pdrgprule->Size();
			for (ULONG ul = 0; ul < ulLoaded; ul++)
			{
				CDSLRule *prule = (*pdrgprule)[ul];
				prule->AddRef();
				pengine->m_pdrgprule->Append(prule);
				const ULONG ulRuleId =
					0 == prule->UlSourceLine() ? ul + 1 : prule->UlSourceLine();
				BOOL fInserted = pengine->m_phmRuleToId->Insert(
					prule, GPOS_NEW(mp) ULONG(ulRuleId));
				GPOS_ASSERT(fInserted);
				(void) fInserted;
			}
			pdrgprule->Release();
		}
	}

	pengine->BucketByRoot();
	m_instance = pengine;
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
	const ULONG ulOpid = (ULONG) eopid;
	CDSLRuleArray *pdrgprule = m_phmOpidToRules->Find(&ulOpid);
	if (nullptr == pdrgprule)
	{
		return m_pdrgpruleEmpty;
	}
	return pdrgprule;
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
	const ULONG ulOpid = (ULONG) eopid;
	CDSLRulePrefixIndex *pindex = m_phmOpidToPrefixIndex->Find(&ulOpid);
	if (nullptr == pindex)
	{
		return GPOS_NEW(mp) CDSLRuleArray(mp);
	}
	const BOOL fTrace = GPOS_FTRACE(EopttracePrintDSLRule);
	CWallClock timer(fTrace);
	CDSLRuleArray *pdrgprule = pindex->PdrgpruleCandidates(mp, pexpr);
	if (fFilterCBO)
	{
		COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
		const CDSLPolicySnapshot *snapshot = nullptr == poctxt
			? nullptr
			: poctxt->PdslPolicySnapshot();
		if (nullptr != snapshot)
		{
			CDSLRuleArray *filtered = snapshot->PdrgpruleCBOCandidates(mp, pdrgprule);
			pdrgprule->Release();
			pdrgprule = filtered;
		}
	}
	if (fTrace)
	{
		COptCtxt *context = COptCtxt::PoctxtFromTLS();
		context->RecordDSLCandidateTiming(timer.ElapsedUS(), pdrgprule->Size());
		if (fFilterCBO)
			context->TraceDSLRouteInput(pexpr, pdrgprule->Size());
	}
	return pdrgprule;
}

CExpressionArray *
CDSLRuleEngine::PdrgpexprBindings(CMemoryPool *mp,
								  COperator::EOperatorId eopid,
								  CGroupExpression *pgexprRoot) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pgexprRoot);
	const ULONG ulOpid = (ULONG) eopid;
	CDSLRulePrefixIndex *pindex = m_phmOpidToPrefixIndex->Find(&ulOpid);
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

BOOL
CDSLRuleEngine::FHasOrdinaryProjSourceRoot() const
{
	for (ULONG ul = 0; ul < m_pdrgprule->Size(); ul++)
	{
		const CDSLOp *popRoot = (*m_pdrgprule)[ul]->PfragSrc()->PopRoot();
		if (EdslopProj == popRoot->Edslop() && !popRoot->FDistinct())
		{
			return true;
		}
	}
	return false;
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
