// Evaluate one source binding for either scheduler and retain failure provenance.
#include "gpopt/dsl/CDSLRuleEngine.h"

#include "gpos/common/CWallClock.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLStatsExperiment.h"
#include "gpopt/optimizer/COptimizerConfig.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

namespace
{
// An eliminating rewrite can rebuild an expression already present below the
// source binding. Direct insertion then finds that descendant group, but merging
// it with its ancestor would create a Memo cycle. Recognize exact bound-tree
// reuse; do not scan or change the Memo's enumeration/merge policy.
BOOL
FMatchesMemoDescendant(CExpression *source, CExpression *target)
{
	GPOS_CHECK_STACK_SIZE;
	for (ULONG ul = 0; ul < source->Arity(); ul++)
	{
		CExpression *child = (*source)[ul];
		if (child->Pop()->FLogical() &&
			((nullptr != child->Pgexpr() && target->Matches(child)) ||
			 FMatchesMemoDescendant(child, target)))
		{
			return true;
		}
	}
	return false;
}
}  // namespace

CDSLRewriteDecision *
CDSLRuleEngine::PdecisionEvaluate(CMemoryPool *mp, const CDSLRule *prule,
								  CExpression *pexpr,
								  BOOL fFingerprint) const
{
	std::string context;
	if (GPOS_FTRACE(EopttracePrintDSLRule))
	{
		const CHAR *path = COptCtxt::PoctxtFromTLS()->GetOptimizerConfig()
			->GetHint()->SzDSLStatsExperimentPath();
		if (nullptr != path && '\0' != path[0])
			context = CDSLStatsExperimentSnapshot::InputContext(pexpr, mp);
	}
	CDSLRewriteDecision *decision = PdecisionEvaluateDirect(mp, prule, pexpr, fFingerprint);
	decision->SetInputContext(std::move(context));
	return decision;
}

CDSLRewriteDecision *
CDSLRuleEngine::PdecisionEvaluateDirect(CMemoryPool *mp,
										const CDSLRule *prule,
										CExpression *pexpr,
										BOOL fFingerprint) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pexpr);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp, pexpr->Pgexpr());
	const BOOL fTrace = GPOS_FTRACE(EopttracePrintDSLRule);
	CWallClock stageTimer(fTrace);
	// Fingerprints are required by the RBO cycle guard, but computing them for
	// every rejected Cascades binding would add work to the legacy CBO path.
	const ULONG ulSourceFingerprint =
		fFingerprint ? CExpression::HashValue(pexpr) : 0;
	CDSLMatcher matcher(pmodel->Pmp(), prule);
	if (!matcher.FMatch(prule->PfragSrc()->PopRoot(), pexpr, pmodel))
	{
		const ULONG ulMatchUs = fTrace ? stageTimer.ElapsedUS() : 0;
		if (fTrace && matcher.FHasFailure() &&
			EdslopSentinel != matcher.EdslopFailureExpected() &&
			nullptr != matcher.SzFailureActual())
		{
			COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
			poctxt->RecordDSLMatchFailure(
				UlRuleId(prule), matcher.UlFailureDepth(), pmodel->Size(),
				(ULONG) matcher.EdslopFailureExpected(), matcher.SzFailureActual(),
				poctxt->UlDSLRouteSequence(pexpr));
		}
		return GPOS_NEW(mp) CDSLRewriteDecision(
			pmodel, nullptr, EdsldecisionMatchRejected, nullptr,
			gpos::ulong_max, ulMatchUs, 0, 0, ulSourceFingerprint, 0);
	}
	const ULONG ulMatchUs = fTrace ? stageTimer.ElapsedUS() : 0;
	if (fTrace)
		stageTimer.Restart();
	const CDSLConstraint *pconFailed = nullptr;
	ULONG ulFailed = gpos::ulong_max;
	if (!CDSLConstraintChecker(pmodel->Pmp()).FCheck(prule, pmodel, &pconFailed, &ulFailed))
	{
		const ULONG ulConstraintUs = fTrace ? stageTimer.ElapsedUS() : 0;
		return GPOS_NEW(mp) CDSLRewriteDecision(
			pmodel, nullptr, EdsldecisionConstraintRejected, pconFailed,
			ulFailed, ulMatchUs, ulConstraintUs, 0, ulSourceFingerprint, 0);
	}
	const ULONG ulConstraintUs = fTrace ? stageTimer.ElapsedUS() : 0;
	if (fTrace)
		stageTimer.Restart();
	CDSLTargetInputOriginArray inputOrigins;
	CDSLPendingCTEs pending;
	CExpression *pexprTarget = CDSLInstantiator(mp).PexprInstantiate(
		prule, pmodel, fTrace ? &inputOrigins : nullptr, &pending);
	if (nullptr != pexprTarget && nullptr != pexpr->Pgexpr() &&
		prule->Pexprdefs()->FHasBindings())
	{
		pexprTarget = CDSLColumnDomain::PexprRestoreJoinKeys(mp, pexpr, pexprTarget);
	}
	if (nullptr != pexprTarget &&
		!pexpr->DeriveOuterReferences()->ContainsAll(
			pexprTarget->DeriveOuterReferences()))
	{
		// A lost local column must not silently become an external parameter.
		// Apply may discharge source correlations, but cannot invent new ones.
		if (fTrace)
		{
			GPOS_TRACE_FORMAT("DSL_INSTANTIATE_TRACE rule_hash=%s status=rejected "
				"reason=introduced_outer_references", prule->SzIdentity());
		}
		pexprTarget->Release();
		pexprTarget = nullptr;
	}
	if (nullptr != pexprTarget && nullptr != pexpr->Pgexpr() &&
		!pexprTarget->Matches(pexpr) &&
		FMatchesMemoDescendant(pexpr, pexprTarget))
	{
		// Removing an existing identity carrier must not manufacture a different
		// carrier. Project/Filter commutation would otherwise turn this no-op
		// into indefinitely many empty Projects and TRUE predicates.
		const BOOL identity = 2 == pexpr->Arity() &&
			((COperator::EopLogicalProject == pexpr->Pop()->Eopid() &&
			  0 == (*pexpr)[1]->Arity()) ||
			 (COperator::EopLogicalSelect == pexpr->Pop()->Eopid() &&
			  CUtils::FScalarConstTrue((*pexpr)[1])));
		if (identity && pexprTarget->Matches((*pexpr)[0]))
		{
			pexprTarget->Release();
			pexpr->AddRef();
			pexprTarget = pexpr;
		}
		else
		{
			// A fresh identity Select admits the equivalent descendant as an
			// alternative without merging ancestor/descendant groups. This is the
			// same representation used by native operator-eliminating xforms.
			pexprTarget = CUtils::PexprLogicalSelect(
				mp, pexprTarget, CUtils::PexprScalarConstBool(mp, true));
		}
		for (SDSLTargetInputOrigin &input : inputOrigins)
		{
			input.m_expression_path.insert(1, "/0");
		}
	}
	const ULONG ulInstantiateUs = fTrace ? stageTimer.ElapsedUS() : 0;
	if (nullptr == pexprTarget)
	{
		return GPOS_NEW(mp) CDSLRewriteDecision(
			pmodel, nullptr, EdsldecisionInstantiateRejected, nullptr,
			gpos::ulong_max, ulMatchUs, ulConstraintUs, ulInstantiateUs,
			ulSourceFingerprint, 0);
	}
	const ULONG ulTargetFingerprint =
		fFingerprint ? CExpression::HashValue(pexprTarget) : 0;
	const EDslRewriteDecisionStatus status = pexprTarget->Matches(pexpr)
		? EdsldecisionDuplicate
		: EdsldecisionReady;
	return GPOS_NEW(mp) CDSLRewriteDecision(
		pmodel, pexprTarget, status, nullptr, gpos::ulong_max, ulMatchUs,
		ulConstraintUs, ulInstantiateUs, ulSourceFingerprint,
		ulTargetFingerprint, inputOrigins, &pending);
}
