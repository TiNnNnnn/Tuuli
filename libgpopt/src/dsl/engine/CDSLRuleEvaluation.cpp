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
// A TRUE Select protects the Memo from ancestor/descendant merges.
// Moving only that carrier across a unary node creates no new computation.
BOOL
FTrueFilter(CExpression *expr)
{
	return expr->Pop()->Eopid() == COperator::EopLogicalSelect &&
		expr->Arity() == 2 && CUtils::FScalarConstTrue((*expr)[1]);
}

BOOL
FMovesCarrier(CExpression *outer, CExpression *inner)
{
	if (!FTrueFilter(outer) || inner->Arity() != 2 || !FTrueFilter((*inner)[0]))
		return false;
	auto *child = (*outer)[0];
	return child->Arity() == 2 && inner->Pop()->Matches(child->Pop()) &&
		(*inner)[1]->Matches((*child)[1]) && (*(*inner)[0])[0]->Matches((*child)[0]);
}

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

CDSLRewriteDecision
CDSLRuleEngine::Evaluate(CMemoryPool *mp, const CDSLRule *prule,
						 CExpression *pexpr, BOOL fFingerprint) const
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pexpr);
	CDSLRewriteDecision::SDetails details;
	const BOOL fTrace = GPOS_FTRACE(EopttracePrintDSLRule);
	if (fTrace)
	{
		const CHAR *path = COptCtxt::PoctxtFromTLS()->GetOptimizerConfig()
			->GetHint()->SzDSLStatsExperimentPath();
		if (nullptr != path && '\0' != path[0])
			details.inputContext = CDSLStatsExperimentSnapshot::InputContext(pexpr, mp);
	}

	CWallClock stageTimer(fTrace);
	if (fFingerprint)
		details.sourceFingerprint = CExpression::HashValue(pexpr);
	CDSLModel *pmodel = nullptr;
	CDSLMatcher matcher(mp, prule);
	const BOOL matched = matcher.FMatchSource(pexpr, &pmodel);
	if (fTrace)
		details.matchUs = stageTimer.ElapsedUS();
	if (!matched)
	{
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
		return CDSLRewriteDecision(pmodel, EdsldecisionMatchRejected, std::move(details));
	}

	if (fTrace)
		stageTimer.Restart();
	const BOOL valid = CDSLConstraintChecker(pmodel->Pmp()).FCheck(
		prule, pmodel, &details.failedConstraint, &details.failedIndex);
	if (fTrace)
		details.constraintUs = stageTimer.ElapsedUS();
	if (!valid)
		return CDSLRewriteDecision(pmodel, EdsldecisionConstraintRejected, std::move(details));

	if (fTrace)
		stageTimer.Restart();
	CDSLPendingCTEs pending;
	CExpression *pexprTarget = CDSLInstantiator(mp, pexpr->Pgexpr()).PexprInstantiate(
		prule, pmodel, fTrace ? &details.inputOrigins : nullptr, &pending);
	if (nullptr != pexprTarget && nullptr != pexpr->Pgexpr() &&
		prule->FUsesTypedBindings())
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
	// Matches walks the whole tree on equality. Recheck only if the carrier changes.
	BOOL same = nullptr != pexprTarget && pexprTarget->Matches(pexpr);
	if (nullptr != pexprTarget && nullptr != pexpr->Pgexpr() && !same &&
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
		same = pexprTarget->Matches(pexpr);
		for (SDSLTargetInputOrigin &input : details.inputOrigins)
		{
			input.m_expression_path.insert(1, "/0");
		}
	}
	if (fTrace)
		details.instantiateUs = stageTimer.ElapsedUS();
	if (nullptr == pexprTarget)
	{
		details.inputOrigins.clear();
		return CDSLRewriteDecision(pmodel, EdsldecisionInstantiateRejected, std::move(details));
	}
	if (fFingerprint)
		details.targetFingerprint = CExpression::HashValue(pexprTarget);
	const BOOL duplicate = same ||
		(pexpr->Pgexpr() && (FMovesCarrier(pexpr, pexprTarget) || FMovesCarrier(pexprTarget, pexpr)));
	const auto status = duplicate ? EdsldecisionDuplicate : EdsldecisionReady;
	return CDSLRewriteDecision(pmodel, status, std::move(details), pexprTarget, &pending);
}
