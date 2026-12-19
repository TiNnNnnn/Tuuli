// Emit CBO and RBO application records in the shared DSL trace format.
#include "CDSLRuleTrace.h"

#include <cstring>

#include "gpos/error/CAutoTrace.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/dsl/CDSLPolicy.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

namespace
{
const CHAR *
SzDSLTraceStage(EDslTraceStage edsltrace)
{
	switch (edsltrace)
	{
		case EdsltraceMatchRejected:
			return "match_rejected";
		case EdsltraceConstraintRejected:
			return "constraint_rejected";
		case EdsltraceInstantiateRejected:
			return "instantiate_rejected";
		case EdsltraceApplied:
			return "applied";
		case EdsltraceDuplicate:
			return "duplicate";
		case EdsltraceBudgetExhausted:
			return "budget_exhausted";
		case EdsltraceBudgetSkipped:
			return "budget_skipped";
	}
	GPOS_ASSERT(!"invalid DSL trace stage");
	return "invalid";
}

}  // namespace

void
gpopt::TraceDSLRule(CMemoryPool *mp, ULONG ulRuleId, EDslTraceStage edsltrace,
			 const CDSLRule *prule, const CExpression *pexprSrc,
			 const CDSLRewriteDecision *decision)
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
	{
		return;
	}

	// A pre-match budget skip is the only event without a decision.
	GPOS_ASSERT((nullptr == decision) == (EdsltraceBudgetSkipped == edsltrace));
	const auto *pmodel = decision ? decision->Pmodel() : nullptr;
	const auto *pexprTgt = decision ? decision->PexprTarget() : nullptr;
	const auto *pconFailed = decision ? decision->PconFailed() : nullptr;
	const ULONG ulFailed = decision ? decision->UlFailedConstraint() : gpos::ulong_max;
	const ULONG ulMatchUs = decision ? decision->UlMatchUs() : 0;
	const ULONG ulConstraintUs = decision ? decision->UlConstraintUs() : 0;
	const ULONG ulInstantiateUs = decision ? decision->UlInstantiateUs() : 0;
	const CHAR *szStage = SzDSLTraceStage(edsltrace);
	const BOOL fVerbose = GPOS_FTRACE(EopttracePrintXformResults);
	COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
	if (nullptr != poctxt)
	{
		poctxt->RecordDSLRuleTrace(
			ulRuleId, (ULONG) edsltrace,
			nullptr == pmodel ? 0 : pmodel->Size());
		poctxt->RecordDSLRouteOutcome(pexprSrc, (ULONG) edsltrace);
		poctxt->RecordDSLRuleTiming(ulRuleId, ulMatchUs, ulConstraintUs,
								 ulInstantiateUs);
		// The experiment stream retains every attempt; compact application events
		// below remain first-per-rule/status for existing trace consumers.
		poctxt->TraceDSLExperimentCandidate(
			prule, "cbo", EdsltraceApplied == edsltrace ? "ready_cbo" : szStage,
			pexprSrc, pexprSrc, pexprTgt, nullptr, ulMatchUs,
			ulConstraintUs, ulInstantiateUs,
			false /* application is known only after Memo insertion */, decision);
		if (nullptr != decision)
		{
			poctxt->TraceDSLCBOEdge(prule, pexprSrc,
				EdsltraceApplied == edsltrace ? "ready_cbo" : szStage);
		}
	}
	// Full xform tracing is explicitly diagnostic. Unlike the cardinality-limited
	// application record below, retain every rejected binding so a later valid
	// alternative is not hidden behind the first failure.
	if (fVerbose && EdsltraceConstraintRejected == edsltrace &&
		nullptr != pconFailed)
	{
		CAutoTrace detail(mp);
		detail.Os()
			<< "DSL_CONSTRAINT_TRACE rule_hash=" << prule->SzIdentity()
			<< " status=rejected constraint="
			<< CDSLConstraintKindTable::SzName(pconFailed->Edslcon())
			<< " constraint_index=" << ulFailed << " bindings="
			<< (nullptr == pmodel ? 0 : pmodel->Size()) << std::endl;
	}
	// Keep machine trace cardinality identical in compact and verbose modes.
	// Reprinting every Cascades attempt can fill the task's fixed trace buffer
	// before ProcessTraceFlags() emits the authoritative rule summaries. Verbose
	// mode enriches the first rule/stage event; full native xform flooding is a
	// separate, explicitly diagnostic runner option.
	const BOOL fFirstEvent =
		nullptr == poctxt ||
		poctxt->FMarkDSLTraceEvent(ulRuleId, (ULONG) edsltrace);
	if (!fFirstEvent)
	{
		return;
	}

	CAutoTrace at(mp);
	IOstream &os = at.Os();

	// Machine-readable line for differential testing against WeTune. Keep the
	// established DSL_RULE block below for humans and existing e2e assertions.
	// Keep this record below the trace subsystem's fixed-size line buffer. Full
	// rules and plans can be arbitrarily large and are printed in the human
	// DSL_RULE block below; embedding them here would make the JSON invalid when
	// the trace buffer inserts a physical newline. The compact record also makes
	// accidental publication of machine traces less likely to expose rule text.
	os << "DSL_TRACE {\"kind\":\"application\",\"engine\":\"pgorca\","
		  "\"rule_id\":"
	   << ulRuleId << ",\"status\":\"" << szStage
	   << "\",\"rule_hash\":\"" << prule->SzIdentity() << "\"";
	if (nullptr != poctxt && nullptr != poctxt->PdslPolicySnapshot())
	{
		const SDSLRulePolicy *policy =
			poctxt->PdslPolicySnapshot()->Ppolicy(prule);
		if (nullptr != policy)
		{
			os << ",\"placement\":\""
			   << SzDSLPlacement(policy->m_edslplacement)
			   << "\",\"phase\":\"" << SzDSLPhase(policy->m_edslphase)
			   << "\",\"priority\":" << policy->m_iPriority;
		}
	}
	if (fVerbose)
	{
		os << ",\"binding_count\":"
		   << (nullptr == pmodel ? 0 : pmodel->Size());
	}
	if (nullptr != poctxt)
	{
		const ULONG ulRouteSequence = poctxt->UlDSLRouteSequence(pexprSrc);
		if (0 != ulRouteSequence)
		{
			os << ",\"route_sequence\":" << ulRouteSequence;
		}
	}
	if (nullptr != decision && !decision->InputContext().empty())
	{
		os << ",\"input_sampling\":\"first_rule_status\",\"input_context\":"
		   << decision->InputContext().c_str();
	}
	// Constraint identity is compact and essential for classifying corpus
	// misses. Emit it even without the very expensive full xform trace.
	if (nullptr != pconFailed)
	{
		os << ",\"failed_constraint\":\""
		   << CDSLConstraintKindTable::SzName(pconFailed->Edslcon())
		   << "\",\"failed_constraint_index\":" << ulFailed;
	}
	os << "}" << std::endl;

	// Rejected candidates can number in the thousands during Cascades
	// exploration. Their compact record above is sufficient to classify the
	// failed stage and map back to the source rule by id. Reprinting the full
	// rule for every rejection can exhaust the trace buffer and truncate a later
	// JSON record. Keep verbose rule text and generated plans for actual rewrites.
	if (nullptr == pexprTgt || !fVerbose)
	{
		return;
	}

	os << "DSL_RULE id=" << ulRuleId << " stage=" << szStage;
	if (nullptr != pmodel)
	{
		os << " bindings=" << pmodel->Size();
	}
	os << std::endl << "Rule: ";
	prule->OsPrint(os);
	os << std::endl;
	if (nullptr != pexprTgt)
	{
		os << "Generated:" << std::endl;
		pexprTgt->OsPrint(os);
	}
}

void
CDSLRuleEngine::TraceRBOOutcome(
	CMemoryPool *mp, const CDSLRule *prule,
	const SDSLRulePolicy *policy,
	const CDSLRewriteDecision *pdecision, CExpression *pexprSource,
	CExpression *pexprTarget, const CHAR *szStatus, const CHAR *szReason,
	const CDSLRule *pruleSelected, CExpression *pexprState,
	const CHAR *szBindingPath) const
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
		return;
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pexprSource);
	GPOS_ASSERT(nullptr != szStatus);
	if (nullptr != pdecision)
	{
		COptCtxt::PoctxtFromTLS()->TraceDSLExperimentCandidate(
			prule, "rbo", szStatus,
			nullptr == pexprState ? pexprSource : pexprState, pexprSource,
			pexprTarget, szBindingPath, pdecision->UlMatchUs(),
			pdecision->UlConstraintUs(), pdecision->UlInstantiateUs(),
			0 == std::strcmp(szStatus, "applied_rbo"), pdecision);
	}

	CAutoTrace trace(mp);
	IOstream &os = trace.Os();
	os << "DSL_TRACE {\"kind\":\"application\",\"engine\":\"pgorca\","
		  "\"rule_id\":"
	   << UlRuleId(prule) << ",\"status\":\"" << szStatus
	   << "\",\"rule_hash\":\"" << prule->SzIdentity()
	   << "\",\"placement\":\"rbo\"";
	if (nullptr != policy)
	{
		os << ",\"phase\":\"" << SzDSLPhase(policy->m_edslphase)
		   << "\",\"priority\":" << policy->m_iPriority
		   << ",\"effect\":\"" << SzDSLEffect(policy->m_edsleffect)
		   << "\",\"order\":\"" << SzDSLOrder(policy->m_edslorder)
		   << "\"";
	}
	const ULONG sourceFingerprint = nullptr == pdecision
		? CExpression::HashValue(pexprSource)
		: pdecision->UlSourceFingerprint();
	const ULONG targetFingerprint = nullptr == pdecision
		? (nullptr == pexprTarget ? 0 : CExpression::HashValue(pexprTarget))
		: pdecision->UlTargetFingerprint();
	os << ",\"source_fingerprint\":" << sourceFingerprint;
	if (nullptr != pexprTarget)
		os << ",\"target_fingerprint\":" << targetFingerprint;
	if (nullptr != szReason)
		os << ",\"reason\":\"" << szReason << "\"";
	if (nullptr != pruleSelected)
	{
		os << ",\"selected_rule_id\":" << UlRuleId(pruleSelected)
		   << ",\"selected_rule_hash\":\""
		   << pruleSelected->SzIdentity() << "\"";
	}
	if (nullptr != pdecision)
	{
		if (!pdecision->InputContext().empty())
		{
			os << ",\"input_sampling\":\"emitted_rbo_outcome\",\"input_context\":"
			   << pdecision->InputContext().c_str();
		}
		os << ",\"match_us\":" << pdecision->UlMatchUs()
		   << ",\"constraint_us\":" << pdecision->UlConstraintUs()
		   << ",\"instantiate_us\":" << pdecision->UlInstantiateUs();
		if (nullptr != pdecision->PconFailed())
		{
			os << ",\"failed_constraint\":\""
			   << CDSLConstraintKindTable::SzName(
					  pdecision->PconFailed()->Edslcon())
			   << "\",\"failed_constraint_index\":"
			   << pdecision->UlFailedConstraint();
		}
	}
	os << "}" << std::endl;
}
