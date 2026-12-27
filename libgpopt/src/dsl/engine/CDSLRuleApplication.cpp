// CBO-only legality and reservation checks after shared rule evaluation.
#include "gpopt/dsl/CDSLRuleEngine.h"

#include "CDSLRuleTrace.h"
#include "gpos/common/CWallClock.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/error/CAutoTrace.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLPolicy.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/operators/CLogical.h"
#include "gpopt/operators/CPhysicalJoin.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/search/CGroup.h"
#include "gpopt/search/CGroupExpression.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

namespace
{
// Ask for child statistics only after the predicate test. Never derive stats
// on a completed group or assume a missing estimate means zero rows.
std::optional<DOUBLE>
InputRows(CMemoryPool *mp, CExpression *input)
{
	const auto *stats = input->Pstats();
	if (!stats && input->Pgexpr())
	{
		auto *group = input->Pgexpr()->Pgroup();
		if (!group->Pstats() && !group->FImplemented() && !group->FDuplicateGroup() &&
			group->FStatsDerivable(mp))
		{
			CExpressionHandle handle(mp);
			handle.Attach(input->Pgexpr());
			handle.DeriveStats(mp, mp, nullptr, nullptr);
		}
		stats = group->Pstats();
	}
	if (!stats) return std::nullopt;
	return stats->Rows().Get();
}

const CHAR *
SearchSkipReason(CMemoryPool *mp, const SDSLRulePolicy &policy, CExpression *expr)
{
	if (policy.m_externalCorrelatedApply)
	{
		// Check the original carrier before a match view can lift an inner
		// comparison into ON and hide the dependency on the immediate left.
		const BOOL external = CUtils::FApply(expr->Pop()) && CUtils::HasOuterRefs(expr) &&
			(CUtils::FCorrelatedApply(expr->Pop()) ||
			 !(*expr)[1]->DeriveOuterReferences()->IsDisjoint((*expr)[0]->DeriveOutputColumns()));
		if (external != *policy.m_externalCorrelatedApply) return "external_correlated_apply";
	}
	if (expr->Arity() != 3 || !(*expr)[2]->Pop()->FScalar()) return nullptr;
	auto *outer = (*expr)[0];
	auto *inner = (*expr)[1];
	if (policy.m_simpleInnerEquality)
	{
		auto *cols = inner->DeriveOutputColumns();
		const BOOL simple = cols->Size() &&
			CPredicateUtils::FSimpleEqualityUsingCols(mp, (*expr)[2], cols);
		if (simple != *policy.m_simpleInnerEquality) return "simple_inner_equality";
	}
	if (policy.m_requireInputStats || policy.m_minInnerOuterRatio)
	{
		const auto left = InputRows(mp, outer);
		if (!left) return policy.m_requireInputStats ? "missing_input_stats" : nullptr;
		if (!policy.m_requireInputStats && *left <= 0) return nullptr;
		const auto right = InputRows(mp, inner);
		if (!right) return policy.m_requireInputStats ? "missing_input_stats" : nullptr;
		if (policy.m_minInnerOuterRatio && *left > 0 && *right / *left < policy.m_minInnerOuterRatio)
			return "min_inner_outer_ratio";
	}
	return nullptr;
}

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

// The operator's current outputs and the Memo group's cached interface can
// differ after pruning. Typed bindings must preserve their observable overlap.
BOOL
FOutputMismatch(CMemoryPool *mp, const CDSLRule *rule, CExpression *source,
				CExpression *target)
{
	const auto *memo = nullptr == source->Pgexpr() ? nullptr : source->DeriveOutputColumns();
	const auto *from = rule->PfragSrc()->PopRoot();
	const auto *to = rule->PfragTgt()->PopRoot();
	const BOOL distinctRows = nullptr != memo &&
		EdslopProj == from->Edslop() && from->FDistinct() &&
		EdslopProj == to->Edslop() && to->FDistinct();
	const auto *emitted = target->DeriveOutputColumns();
	// Covering the Memo outputs prevents loss. DISTINCT must also hide private keys.
	if (memo && (distinctRows ? emitted->Equals(memo) : emitted->ContainsAll(memo)))
		return false;

	CExpressionHandle handle(mp);
	handle.Attach(source);
	CAutoRef<CColRefSet> outputs(
		CLogical::PopConvert(source->Pop())->DeriveOutputColumns(mp, handle));
	CColRefSetIter iter(*outputs);
	while (iter.Advance())
	{
		auto *col = iter.Pcr();
		if (!col->FObservable())
			continue;
		const BOOL visible = nullptr == memo || memo->FMember(col);
		const BOOL present = emitted->FMember(col);
		// DISTINCT can consume private grouping keys but cannot expose them.
		if ((visible && !present) || (distinctRows && !visible && present))
			return true;
	}
	return false;
}

BOOL
FCanInsert(CMemoryPool *mp, const CDSLRule *rule, CExpression *source,
		   CExpression *target)
{
	const BOOL mismatch = rule->FUsesTypedBindings() &&
		FOutputMismatch(mp, rule, source, target);
	if (!mismatch && (nullptr == source->Pgexpr() ||
		!FTargetDependsOnGroup(mp, target, source->Pgexpr()->Pgroup())))
		return true;

	if (GPOS_FTRACE(EopttracePrintDSLRule))
	{
		GPOS_TRACE_FORMAT(
			"DSL_INSTANTIATE_TRACE rule_hash=%s status=rejected reason=%s",
			rule->SzIdentity(), mismatch ? "missing_source_operator_outputs"
										: "target_depends_on_source_group");
	}
	return false;
}
}  // namespace

CExpression *
CDSLRuleEngine::PexprApply(CMemoryPool *mp, const CDSLRule *prule,
						   CExpression *pexpr, CExpression **alternative) const
{
	if (alternative) *alternative = nullptr;
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pexpr);

	COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
	const auto *snapshot = poctxt->PdslPolicySnapshot();
	const auto *policy = nullptr == snapshot ? nullptr : snapshot->Ppolicy(prule);
	if (nullptr != policy &&
		(!policy->m_fEnabled || EdslplacementCBO != policy->m_edslplacement))
	{
		return nullptr;
	}
	const ULONG ulRuleId = policy ? policy->m_ulRuleId : UlRuleId(prule);
	const ULONG ulNodeId = nullptr == pexpr->Pgexpr()
		? gpos::ulong_max
		: pexpr->Pgexpr()->Pgroup()->Id();
	if (poctxt->FDSLAlternativeBudgetExhausted(ulRuleId, policy, ulNodeId))
	{
		// This binding was deliberately not inspected. Keep it distinct from
		// budget_exhausted, which follows a complete source match and target build.
		TraceDSLRule(mp, ulRuleId, EdsltraceBudgetSkipped, prule, pexpr);
		return nullptr;
	}

	if (policy && policy->FHasSearchGuard())
	{
		if (const CHAR *reason = SearchSkipReason(mp, *policy, pexpr))
		{
			if (GPOS_FTRACE(EopttracePrintDSLRule))
			{
				CAutoTrace trace(mp);
				trace.Os() << "DSL_TRACE {\"kind\":\"policy_skip\",\"engine\":\"pgorca\",\"rule_hash\":\""
						   << prule->SzIdentity() << "\",\"reason\":\"" << reason
						   << "\",\"route_sequence\":" << poctxt->UlDSLRouteSequence(pexpr) << "}" << std::endl;
			}
			return nullptr;
		}
	}

	const auto publish = [&](CDSLRewriteDecision &decision) -> CExpression * {
		EDslTraceStage stage = EdsltraceInstantiateRejected;
		switch (decision.Status())
		{
			case EdsldecisionMatchRejected:
				stage = EdsltraceMatchRejected;
				break;
			case EdsldecisionConstraintRejected:
				stage = EdsltraceConstraintRejected;
				break;
			case EdsldecisionDuplicate:
				stage = EdsltraceDuplicate;
				break;
			case EdsldecisionInstantiateRejected:
				break;
			case EdsldecisionReady:
				if (FCanInsert(mp, prule, pexpr, decision.PexprTarget()))
					stage = poctxt->FReserveDSLAlternative(ulRuleId, policy, ulNodeId)
						? EdsltraceApplied : EdsltraceBudgetExhausted;
				break;
		}
		TraceDSLRule(mp, ulRuleId, stage, prule, pexpr, &decision);
		if (EdsltraceApplied != stage)
			return nullptr;

		// Keep the expansion for statistics, as native FullJoin does. Leave it
		// executable when the original join has no usable hash implementation.
		const BOOL statsOnly = policy && policy->m_statsOnlyIfHashable &&
			!GPOS_FTRACE(EopttraceExpandFullJoin) &&
			GPOPT_FENABLED_XFORM(CXform::ExfFullOuterJoin2HashJoin) &&
			pexpr->Pop()->Eopid() == COperator::EopLogicalFullOuterJoin &&
			!CUtils::HasOuterRefs(pexpr) && !CUtils::HasOuterRefs((*pexpr)[0]) &&
			!CUtils::HasOuterRefs((*pexpr)[1]) && !(*pexpr)[2]->DeriveHasSubquery() &&
			CPhysicalJoin::FHashJoinCompatible((*pexpr)[2], (*pexpr)[0], (*pexpr)[1]);
		CExpression *result = decision.PexprDetachTarget(statsOnly);
		if (GPOS_FTRACE(EopttracePrintDSLRule))
			poctxt->RegisterDSLPendingAlternative(result, prule, decision.TargetInputOrigins());
		return result;
	};
	auto decision = Evaluate(mp, prule, pexpr);
	auto *target = publish(decision);
	if (!target || !alternative || target->Arity() != 2 ||
		(*target)[0]->Pop()->Eopid() != COperator::EopLogicalLeftOuterCorrelatedApply ||
		poctxt->FDSLAlternativeBudgetExhausted(ulRuleId, policy, ulNodeId))
		return target;
	const BOOL trace = GPOS_FTRACE(EopttracePrintDSLRule);
	CWallClock timer(trace);
	CAutoRef<CExpression> grouped(CDSLInstantiator::PexprGroupedBind(mp, prule, target));
	if (!grouped.Value() || !pexpr->DeriveOuterReferences()->ContainsAll(grouped->DeriveOuterReferences()))
		return target;
	CDSLRewriteDecision::SDetails details;
	if (trace)
	{
		details.instantiateUs = timer.ElapsedUS();
		details.inputContext = decision.InputContext();
		details.inputOrigins = decision.TargetInputOrigins();
		// The new grouping is between the consumer and its Bind.
		for (auto &input : details.inputOrigins)
			if (input.m_expression_path.compare(0, 3, "r/0") == 0)
				input.m_expression_path.insert(3, "/0");
	}
	decision.Pmodel()->AddRef();
	CDSLRewriteDecision extra(decision.Pmodel(), EdsldecisionReady, std::move(details), grouped.Reset());
	*alternative = publish(extra);
	return target;
}
