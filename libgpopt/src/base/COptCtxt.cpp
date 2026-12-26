//---------------------------------------------------------------------------
//	Greenplum Database
//	Copyright (C) 2009 Greenplum, Inc.
//
//	@filename:
//		COptCtxt.cpp
//
//	@doc:
//		Implementation of optimizer context
//---------------------------------------------------------------------------

#include "gpopt/base/COptCtxt.h"

#include <cstring>
#include <functional>
#include <iomanip>
#include <map>
#include <sstream>
#include <utility>

#include "gpos/base.h"
#include "gpos/common/CAutoP.h"
#include "gpos/error/CAutoTrace.h"
#include "gpos/error/ILogger.h"

#include "gpopt/base/CDefaultComparator.h"
#include "gpopt/base/CCostContext.h"
#include "gpopt/base/COptimizationContext.h"
#include "gpopt/base/CEnfdOrder.h"
#include "gpopt/base/CEnfdDistribution.h"
#include "gpopt/cost/ICostModel.h"
#include "gpopt/eval/IConstExprEvaluator.h"
#include "gpopt/dsl/CDSLPolicy.h"
#include "gpopt/dsl/CDSLRewriteDecision.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/dsl/CDSLStatsExperiment.h"
#include "gpopt/exception.h"
#include "gpopt/operators/CExpression.h"
#include "gpopt/optimizer/COptimizerConfig.h"
#include "gpopt/search/CGroupExpression.h"
#include "naucrates/statistics/IStatistics.h"
#include "naucrates/traceflags/traceflags.h"


using namespace gpopt;
using namespace gpnaucrates;

// value of the first value part id
ULONG COptCtxt::m_ulFirstValidPartId = 1;

namespace
{
std::string JsonEscape(const std::string &value);
void EmitExperimentCandidate(CMemoryPool *mp, const CHAR *experiment,
							 const std::string &suffix);
}  // namespace

//---------------------------------------------------------------------------
//	@function:
//		COptCtxt::COptCtxt
//
//	@doc:
//		ctor
//
//---------------------------------------------------------------------------
COptCtxt::COptCtxt(CMemoryPool *mp, CColumnFactory *col_factory,
				   CMDAccessor *md_accessor, IConstExprEvaluator *pceeval,
				   COptimizerConfig *optimizer_config)
	: CTaskLocalStorageObject(CTaskLocalStorage::EtlsidxOptCtxt),
	  m_mp(mp),
	  m_pcf(col_factory),
	  m_pmda(md_accessor),
	  m_pceeval(pceeval),
	  m_pcomp(GPOS_NEW(m_mp) CDefaultComparator(pceeval)),
	  m_auPartId(m_ulFirstValidPartId),
	  m_pcteinfo(nullptr),
	  m_pdrgpcrSystemCols(nullptr),
	  m_optimizer_config(optimizer_config),
	  m_fDMLQuery(false),
	  m_has_master_only_tables(false),
	  m_has_replicated_tables(false),
	  m_scanid_to_part_map(nullptr),
	  m_selector_id_counter(0),
	  m_dsl_trace_events(nullptr),
	  m_dsl_rule_trace_counters(nullptr),
	  m_ulDSLBindingCalls(0),
	  m_ulDSLBindingBuildUs(0),
	  m_ulDSLBindingsBuilt(0),
	  m_ulDSLCandidateCalls(0),
	  m_ulDSLCandidateLookupUs(0),
	  m_ulDSLCandidatesFound(0),
	  m_dsl_progress_clock(false),
	  m_pocDSLProgressRoot(nullptr),
	  m_ulDSLProgressStage(0),
	  m_ulDSLProgressSequence(0),
	  m_ulDSLGeneratedAlternatives(0),
	  m_ulDSLExperimentSequence(0),
	  m_ulDSLExperimentCandidates(0),
	  m_ulDSLExperimentApplications(0),
	  m_ulDSLRouteInputs(0),
	  m_pexprDSLRouteInput(nullptr),
	  m_ulDSLRouteSequence(0),
	  m_rgulDSLRouteOutcomes{0, 0, 0, 0, 0, 0, 0},
	  m_ulDSLMemoVersion(0),
	  m_dsl_generated_alternatives_by_rule(nullptr),
	  m_pdslPolicySnapshot(nullptr),
	  m_pdslStatsExperimentSnapshot(nullptr)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != col_factory);
	GPOS_ASSERT(nullptr != md_accessor);
	GPOS_ASSERT(nullptr != pceeval);
	GPOS_ASSERT(nullptr != m_pcomp);
	GPOS_ASSERT(nullptr != optimizer_config);
	GPOS_ASSERT(nullptr != optimizer_config->GetCostModel());

	m_pcteinfo = GPOS_NEW(m_mp) CCTEInfo(m_mp);
	m_cost_model = optimizer_config->GetCostModel();
	m_direct_dispatchable_filters = GPOS_NEW(mp) CExpressionArray(mp);
	m_scanid_to_part_map = GPOS_NEW(m_mp) UlongToBitSetMap(m_mp);
	m_part_selector_info = GPOS_NEW(m_mp) SPartSelectorInfo(m_mp);
	m_dsl_trace_events = GPOS_NEW(m_mp) CBitSet(m_mp);
	m_dsl_rule_trace_counters =
		GPOS_NEW(m_mp) UlongToDSLRuleTraceCountersMap(m_mp);
	m_dsl_generated_alternatives_by_rule =
		GPOS_NEW(m_mp) UlongToUlongMap(m_mp);

	CDSLRuleEngine *pengine = CDSLRuleEngine::Instance();
	GPOS_ASSERT(nullptr != pengine);
	CWStringDynamic strPolicyErrors(m_mp);
	CDSLPolicy *ppolicy = nullptr;
	const CHAR *szPolicyPath =
		m_optimizer_config->GetHint()->SzDSLRulePolicyPath();
	if (nullptr != szPolicyPath && '\0' != szPolicyPath[0])
	{
		ppolicy = CDSLPolicyLoader::PpolicyLoadFile(
			m_mp, szPolicyPath, &strPolicyErrors);
		if (nullptr == ppolicy)
		{
			GPOS_RAISE(gpopt::ExmaGPOPT, gpopt::ExmiInvalidConfiguration,
					   strPolicyErrors.GetBuffer());
		}
	}
	m_pdslPolicySnapshot = CDSLPolicySnapshot::PsnapshotCompile(
		m_mp, pengine->PdrgpruleAll(), ppolicy, &strPolicyErrors);
	CRefCount::SafeRelease(ppolicy);
	if (nullptr == m_pdslPolicySnapshot)
	{
		GPOS_RAISE(gpopt::ExmaGPOPT, gpopt::ExmiInvalidConfiguration,
				   strPolicyErrors.GetBuffer());
	}
}


//---------------------------------------------------------------------------
//	@function:
//		COptCtxt::~COptCtxt
//
//	@doc:
//		dtor
//		Does not de-allocate memory pool!
//
//---------------------------------------------------------------------------
COptCtxt::~COptCtxt()
{
	GPOS_DELETE(m_pcf);
	GPOS_DELETE(m_pcomp);
	m_pceeval->Release();
	m_pcteinfo->Release();
	m_optimizer_config->Release();
	CRefCount::SafeRelease(m_pdrgpcrSystemCols);
	CRefCount::SafeRelease(m_direct_dispatchable_filters);
	m_scanid_to_part_map->Release();
	m_part_selector_info->Release();
	m_dsl_trace_events->Release();
	m_dsl_rule_trace_counters->Release();
	m_dsl_generated_alternatives_by_rule->Release();
	GPOS_DELETE(m_pdslPolicySnapshot);
	GPOS_DELETE(m_pdslStatsExperimentSnapshot);
	GPOS_DELETE(m_pendingDSLStatsExperiment);
}

CDSLStatsExperimentSnapshot *
COptCtxt::PpendingDSLStatsExperiment()
{
	if (nullptr != m_pendingDSLStatsExperiment)
		return m_pendingDSLStatsExperiment;
	const CHAR *path =
		m_optimizer_config->GetHint()->SzDSLStatsExperimentPath();
	if (nullptr == path || '\0' == path[0])
	{
		return nullptr;
	}
	CWStringDynamic errors(m_mp);
	m_pendingDSLStatsExperiment = CDSLStatsExperimentSnapshot::PsnapshotReadFile(m_mp, path, &errors);
	if (nullptr == m_pendingDSLStatsExperiment)
		GPOS_RAISE(gpopt::ExmaGPOPT, gpopt::ExmiInvalidConfiguration, errors.GetBuffer());
	return m_pendingDSLStatsExperiment;
}

void
COptCtxt::InitializeDSLStatsExperiment(const CExpression *root)
{
	GPOS_ASSERT(nullptr == m_pdslStatsExperimentSnapshot);
	if (nullptr == PpendingDSLStatsExperiment())
		return;
	CWStringDynamic errors(m_mp);
	if (!m_pendingDSLStatsExperiment->FResolve(root, &errors))
		GPOS_RAISE(gpopt::ExmaGPOPT, gpopt::ExmiInvalidConfiguration, errors.GetBuffer());
	m_pdslStatsExperimentSnapshot = std::exchange(m_pendingDSLStatsExperiment, nullptr);
	for (const std::string &suffix : m_dsl_pending_experiment_candidates)
	{
		EmitExperimentCandidate(m_mp, m_pdslStatsExperimentSnapshot->SzId(),
							 suffix);
	}
	m_dsl_pending_experiment_candidates.clear();
	if (GPOS_FTRACE(EopttracePrintDSLRule))
	{
		// CEngine calls this after preprocessing, before InitLogicalExpression.
		// Record existing input only, without deriving statistics or Memo state.
		std::ostringstream value;
		value << "{\"schema_version\":1,\"experiment\":\""
			<< JsonEscape(m_pdslStatsExperimentSnapshot->SzId())
			<< "\",\"preceding_rule_candidates\":" << m_ulDSLExperimentCandidates
			<< ",\"preceding_cost_candidates\":" << m_ulDSLExperimentCostEvents
			<< ",\"preceding_search_checks\":" << m_ulDSLExperimentSearchChecks
			<< ",\"input_context\":"
			<< CDSLStatsExperimentSnapshot::InputContext(root, m_mp, true) << "}";
		for (const std::string &record : CDSLStatsExperimentSnapshot::ContextRecords(
			1, "query_input_context", value.str()))
		{
			CAutoTrace trace(m_mp);
			trace.Os() << record.c_str() << std::endl;
		}
	}
}

void
COptCtxt::RegisterDSLStatsExperimentGroup(const COperator *pop, CGroup *group)
{
	if (nullptr == m_pdslStatsExperimentSnapshot)
	{
		return;
	}
	const SDSLStatsExperimentTarget *target =
		m_pdslStatsExperimentSnapshot->Ptarget(pop);
	if (nullptr != target)
	{
		m_dsl_stats_group_targets[group] = target;
	}
}

namespace
{
std::string
JsonEscape(const std::string &value)
{
	std::string escaped;
	for (CHAR ch : value)
	{
		switch (ch)
		{
			case '"':
			case '\\':
				escaped.push_back('\\');
				escaped.push_back(ch);
				break;
			case '\n':
				escaped.append("\\n");
				break;
			case '\r':
				escaped.append("\\r");
				break;
			case '\t':
				escaped.append("\\t");
				break;
			case '\b':
				escaped.append("\\b");
				break;
			case '\f':
				escaped.append("\\f");
				break;
			default:
				escaped.push_back(ch);
		}
	}
	return escaped;
}

void
EmitExperimentCandidate(CMemoryPool *mp, const CHAR *experiment,
						const std::string &suffix)
{
	CAutoTrace trace(mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"rule_candidate\","
				   << "\"engine\":\"pgorca\",\"experiment\":\""
				   << JsonEscape(experiment).c_str() << "\"" << suffix.c_str()
				   << std::endl;
}

IStatistics *
PstatsScaleForExperiment(CMemoryPool *mp, IStatistics *stats,
						 const SDSLStatsExperimentTarget *target,
						 const CHAR *experiment, const CHAR *site,
						 BOOL trace_event,
						 const CGroup *group,
						 std::unordered_set<const SDSLStatsExperimentTarget *> *consumed)
{
	if (nullptr == target)
	{
		return nullptr;
	}
	if (target->m_inject && GPOS_FTRACE(EopttracePrintDSLRule))
	{
		consumed->insert(target);
	}
	if (trace_event && GPOS_FTRACE(EopttracePrintDSLRule))
	{
		CAutoTrace trace(mp);
		const std::string escaped_experiment = JsonEscape(experiment);
		const std::string escaped_relations = JsonEscape(target->m_relations);
		const std::string escaped_fingerprint =
			JsonEscape(target->m_fingerprint);
		const std::string escaped_operator = JsonEscape(target->m_operator);
		trace.Os() << "DSL_TRACE {\"kind\":\""
				   << (target->m_inject ? "stats_injection"
									: "stats_observation")
				   << "\","
				   << "\"experiment\":\"" << escaped_experiment.c_str()
				   << "\",\"fingerprint\":\""
				   << escaped_fingerprint.c_str() << "\",\"operator\":\""
				   << escaped_operator.c_str() << "\"";
		if (!target->m_relations.empty())
		{
			trace.Os() << ",\"relations\":\""
					   << escaped_relations.c_str() << "\"";
		}
		trace.Os() << ","
				   << "\"site\":\"" << site << "\","
				   << "\"native_rows\":" << stats->Rows().Get();
		if (nullptr != group)
			trace.Os() << ",\"group\":" << group->Id();
		if (target->m_inject)
		{
			trace.Os() << ",\"rows\":" << target->m_rows
					   << ",\"changed\":"
					   << (stats->Rows() == CDouble(target->m_rows) ? "false" : "true");
		}
		trace.Os() << "}" << std::endl;
	}
	if (!target->m_inject || stats->Rows() == CDouble(target->m_rows))
	{
		return nullptr;
	}
	return stats->ScaleStats(mp, CDouble(target->m_rows) / stats->Rows());
}
}  // namespace

IStatistics *
COptCtxt::PstatsApplyDSLExperiment(CMemoryPool *mp, const CExpression *expr,
										IStatistics *stats)
{
	return nullptr == m_pdslStatsExperimentSnapshot
		? nullptr
		: PstatsScaleForExperiment(
			  mp, stats, m_pdslStatsExperimentSnapshot->Ptarget(expr),
			  m_pdslStatsExperimentSnapshot->SzId(), "expression", true,
			  nullptr == expr->Pgexpr() ? nullptr : expr->Pgexpr()->Pgroup(),
			  &m_dsl_stats_consumed_targets);
}

IStatistics *
COptCtxt::PstatsApplyDSLExperiment(CMemoryPool *mp, const CGroup *group,
										IStatistics *stats)
{
	const auto found = m_dsl_stats_group_targets.find(group);
	return m_dsl_stats_group_targets.end() == found
		? nullptr
		: PstatsScaleForExperiment(
			  mp, stats, found->second,
			  m_pdslStatsExperimentSnapshot->SzId(), "memo_group",
			  m_dsl_stats_traced_groups.insert(group).second,
			  group,
			  &m_dsl_stats_consumed_targets);
}

void
COptCtxt::TraceDSLStatsLifecycle(const CGroup *group, const IStatistics *stats)
{
	if (nullptr == m_pdslStatsExperimentSnapshot || !GPOS_FTRACE(EopttracePrintDSLRule) || group->FScalar())
		return;
	std::ostringstream out;
	out << std::setprecision(17);
	out << "DSL_TRACE {\"kind\":\"group_stats_lifecycle\",\"experiment\":\""
		<< JsonEscape(m_pdslStatsExperimentSnapshot->SzId())
		<< "\",\"sequence\":" << ++m_ulDSLStatsLifecycleEvents
		<< ",\"preceding_rule_candidates\":" << m_ulDSLExperimentCandidates
		<< ",\"preceding_cost_candidates\":" << m_ulDSLExperimentCostEvents
		<< ",\"memo_version\":" << m_ulDSLMemoVersion
		<< ",\"group\":" << group->Id()
		<< ",\"status\":\"" << (nullptr == stats ? "reset" : "available")
		<< "\",\"scope\":\"group_cache_after_write\",\"rows\":";
	if (nullptr != stats && std::isfinite(stats->Rows().Get()))
		out << stats->Rows().Get();
	else
		out << "null";
	out << ",\"empty\":";
	if (nullptr != stats)
		out << (stats->IsEmpty() ? "true" : "false");
	else
		out << "null";
	out << "}";
	CAutoTrace trace(m_mp);
	trace.Os() << out.str().c_str() << std::endl;
}

void
COptCtxt::TraceDSLExperimentCost(const CGroupExpression *expr,
	const COptimizationContext *context, ULONG request, const CHAR *status,
	CCostContext *cost)
{
	if (nullptr == m_pdslStatsExperimentSnapshot || !GPOS_FTRACE(EopttracePrintDSLRule))
		return;
	CAutoTrace trace(m_mp);
	auto &out = trace.Os();
	out << "DSL_TRACE {\"kind\":\"cost_candidate\",\"experiment\":\""
		<< JsonEscape(m_pdslStatsExperimentSnapshot->SzId()).c_str()
		<< "\",\"sequence\":" << ++m_ulDSLExperimentCostEvents
		<< ",\"preceding_rule_candidates\":" << m_ulDSLExperimentCandidates
		<< ",\"stats_lifecycle_sequence\":" << m_ulDSLStatsLifecycleEvents
		<< ",\"memo_version\":" << m_ulDSLMemoVersion
		<< ",\"group\":" << expr->Pgroup()->Id()
		<< ",\"group_expression\":" << expr->Id()
		<< ",\"operator\":\"" << expr->Pop()->SzId()
		<< "\",\"optimization_context\":" << context->Id()
		<< ",\"search_stage\":" << context->UlSearchStageIndex()
		<< ",\"optimization_request\":" << request
		<< ",\"status\":\"" << status << "\"";
	const auto *required = context->Prpp();
	out << ",\"required_columns\":" << required->PcrsRequired()->Size()
		<< ",\"required_order_columns\":" << required->Peo()->PosRequired()->UlSortColumns()
		<< ",\"required_order_matching\":" << (ULONG) required->Peo()->Eom()
		<< ",\"required_distribution_type\":" << (ULONG) required->Ped()->PdsRequired()->Edt();
	if (nullptr != context->PccBest())
		out << ",\"context_best_cost_at_event\":" << context->PccBest()->Cost().Get();
	const auto *origin = expr->PgexprOrigin();
	if (nullptr != origin)
		out << ",\"origin_group\":" << origin->Pgroup()->Id()
			<< ",\"origin_expression\":" << origin->Id();
	// Preserve intermediate logical lowering (for example Anchor -> Sequence).
	// These are existing Memo provenance links, not inferred rule dependencies.
	out << ",\"origin_chain\":[";
	for (const auto *ancestor = origin; nullptr != ancestor;
		 ancestor = ancestor->PgexprOrigin())
	{
		if (ancestor != origin) out << ",";
		out << "{\"group\":" << ancestor->Pgroup()->Id()
			<< ",\"group_expression\":" << ancestor->Id()
			<< ",\"operator\":\"" << ancestor->Pop()->SzId() << "\"}";
	}
	out << "]";
	// Snapshot known generators at this costing event, not after Memo mutation.
	// Duplicates and exposed inputs are evidence, not exclusive/causal credit.
	out << ",\"dsl_origin_instances\":[";
	BOOL firstOrigin = true;
	ULONG originDepth = 0;
	for (const auto *ancestor = expr; nullptr != ancestor;
		 ancestor = ancestor->PgexprOrigin(), ++originDepth)
	{
		const auto *producers = DSLGroupExpressionOrigins(ancestor);
		if (nullptr == producers)
			continue;
		for (const auto &producer : *producers)
		{
			if (!firstOrigin) out << ",";
			firstOrigin = false;
			out << "{\"candidate_sequence\":" << producer.m_candidate_sequence
				<< ",\"rule_hash\":\"" << producer.m_prule->SzIdentity()
				<< "\",\"origin_depth\":" << originDepth
				<< ",\"group\":" << ancestor->Pgroup()->Id()
				<< ",\"group_expression\":" << ancestor->Id()
				<< ",\"target_path\":\"" << producer.m_target_path.c_str()
				<< "\",\"relation\":\"" << producer.m_relation.c_str()
				<< "\",\"outcome\":\"" << producer.m_outcome.c_str() << "\"}";
		}
	}
	out << "]";
	if (nullptr != cost)
	{
		cost->SetDSLTraceCandidate(m_ulDSLExperimentCostEvents);
		// This is the evaluated candidate, before best-context insertion/selection.
		out << ",\"cost\":" << cost->Cost().Get()
			<< ",\"cost_kind\":\"" << (cost->FPruned() ? "lower_bound" : "computed") << "\"";
		const auto *stats = cost->Pstats();  // Access cached stats only.
		if (nullptr != stats && std::isfinite(stats->Rows().Get()))
			out << ",\"rows\":" << stats->Rows().Get();
		const auto *stats_expr = cost->PgexprForStats();
		if (nullptr != stats_expr)
			out << ",\"stats_group\":" << stats_expr->Pgroup()->Id()
				<< ",\"stats_expression\":" << stats_expr->Id();
		out << ",\"child_contexts\":[";
		const auto *children = cost->Pdrgpoc();
		for (ULONG i = 0; nullptr != children && i < children->Size(); ++i)
		{
			if (i > 0) out << ",";
			out << "{\"index\":" << i << ",\"group\":" << (*children)[i]->Pgroup()->Id()
				<< ",\"optimization_context\":" << (*children)[i]->Id();
			const auto *best = (*children)[i]->PccBest();
			out << ",\"cost_candidate_sequence\":" << (nullptr == best ? 0 : best->UlDSLTraceCandidate()) << "}";
		}
		out << "]";
	}
	out << "}" << std::endl;
}

void
COptCtxt::TraceDSLExperimentCostLifecycle(const CHAR *status, const CCostContext *candidate,
	const CCostContext *previous, const COptimizationContext *owner)
{
	if (nullptr == m_pdslStatsExperimentSnapshot || !GPOS_FTRACE(EopttracePrintDSLRule))
		return;
	CAutoTrace trace(m_mp);
	if (nullptr == owner) owner = candidate->Poc();
	trace.Os() << "DSL_TRACE {\"kind\":\"cost_lifecycle\",\"experiment\":\""
		<< JsonEscape(m_pdslStatsExperimentSnapshot->SzId()).c_str()
		<< "\",\"sequence\":" << ++m_ulDSLExperimentCostLifecycleEvents
		<< ",\"status\":\"" << status
		<< "\",\"candidate_sequence\":" << candidate->UlDSLTraceCandidate()
		<< ",\"previous_candidate_sequence\":" << (nullptr == previous ? 0 : previous->UlDSLTraceCandidate())
		<< ",\"group\":" << owner->Pgroup()->Id()
		<< ",\"optimization_context\":" << owner->Id()
		<< ",\"preceding_rule_candidates\":" << m_ulDSLExperimentCandidates
		<< ",\"preceding_cost_candidates\":" << m_ulDSLExperimentCostEvents
		<< ",\"preceding_search_checks\":" << m_ulDSLExperimentSearchChecks
		<< ",\"stats_lifecycle_sequence\":" << m_ulDSLStatsLifecycleEvents
		<< "}" << std::endl;
}

void
COptCtxt::BeginDSLProgress(const COptimizationContext *root, ULONG stage)
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
		return;
	m_pocDSLProgressRoot = root;
	m_ulDSLProgressStage = stage;
	m_dsl_progress_clock.Restart();
}

void
COptCtxt::EndDSLProgress(const COptimizationContext *root)
{
	if (m_pocDSLProgressRoot == root)
		m_pocDSLProgressRoot = nullptr;
}

void
COptCtxt::TraceDSLProgress(const CCostContext *candidate,
	const CCostContext *previous, const COptimizationContext *owner)
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule) || owner != m_pocDSLProgressRoot)
		return;
	CAutoTrace trace(m_mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"optimizer_progress\","
				   << "\"engine\":\"pgorca\",\"stage\":" << m_ulDSLProgressStage
				   << ",\"sequence\":" << ++m_ulDSLProgressSequence
				   << ",\"elapsed_us\":" << m_dsl_progress_clock.ElapsedUS()
				   << ",\"cost\":" << candidate->Cost().Get();
	if (nullptr != previous)
		trace.Os() << ",\"previous_cost\":" << previous->Cost().Get();
	trace.Os() << ",\"memo_version\":" << m_ulDSLMemoVersion
				   << ",\"candidates_found\":" << m_ulDSLCandidatesFound
				   << ",\"generated_alternatives\":" << m_ulDSLGeneratedAlternatives
				   << "}" << std::endl;
}

void
COptCtxt::TraceDSLExperimentSelectedCost(const CExpression *expr, ULONG node, ULONG parent)
{
	if (nullptr == m_pdslStatsExperimentSnapshot || !GPOS_FTRACE(EopttracePrintDSLRule)
		|| !expr->Pop()->FPhysical())
		return;
	CAutoTrace trace(m_mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"cost_lifecycle\",\"experiment\":\""
		<< JsonEscape(m_pdslStatsExperimentSnapshot->SzId()).c_str()
		<< "\",\"sequence\":" << ++m_ulDSLExperimentCostLifecycleEvents
		<< ",\"status\":\"selected_plan\",\"candidate_sequence\":" << expr->UlDSLTraceCandidate()
		<< ",\"plan_node\":" << node << ",\"parent_plan_node\":" << parent
		<< ",\"operator\":\"" << expr->Pop()->SzId()
		<< "\",\"cost\":" << expr->Cost().Get() << "}" << std::endl;
}

void
COptCtxt::TraceDSLExperimentSearchCheck(const CHAR *check, const CHAR *status,
	const CGroupExpression *expr, const CReqdPropPlan *required, ULONG request,
	const CCostContext *incumbent, DOUBLE lower_bound, const CCostContext *child, ULONG child_index)
{
	if (nullptr == m_pdslStatsExperimentSnapshot || !GPOS_FTRACE(EopttracePrintDSLRule))
		return;
	CAutoTrace trace(m_mp);
	auto &out = trace.Os();
	out << "DSL_TRACE {\"kind\":\"search_check\",\"experiment\":\""
		<< JsonEscape(m_pdslStatsExperimentSnapshot->SzId()).c_str()
		<< "\",\"sequence\":" << ++m_ulDSLExperimentSearchChecks
		<< ",\"check\":\"" << check << "\",\"status\":\"" << status
		<< "\",\"group\":" << expr->Pgroup()->Id() << ",\"group_expression\":" << expr->Id()
		<< ",\"operator\":\"" << expr->Pop()->SzId()
		<< "\",\"preceding_cost_candidates\":" << m_ulDSLExperimentCostEvents
		<< ",\"preceding_rule_candidates\":" << m_ulDSLExperimentCandidates
		<< ",\"memo_version\":" << m_ulDSLMemoVersion
		<< ",\"required_columns\":" << required->PcrsRequired()->Size()
		<< ",\"required_order_columns\":" << required->Peo()->PosRequired()->UlSortColumns()
		<< ",\"required_distribution_type\":" << (ULONG) required->Ped()->PdsRequired()->Edt();
	if (request != gpos::ulong_max)
		out << ",\"optimization_request\":" << request;
	if (nullptr != incumbent)
		out << ",\"incumbent_candidate\":" << incumbent->UlDSLTraceCandidate()
			<< ",\"incumbent_context\":" << incumbent->Poc()->Id()
			<< ",\"incumbent_cost\":" << incumbent->Cost().Get();
	if (lower_bound >= 0)
		out << ",\"lower_bound\":" << lower_bound;
	if (nullptr != child)
		out << ",\"optimized_child_candidate\":" << child->UlDSLTraceCandidate()
			<< ",\"optimized_child_index\":" << child_index;
	out << "}" << std::endl;
}

void
COptCtxt::TraceDSLExperimentOutcome(
	DOUBLE optimizer_cost, ULONG selected_plan_nodes,
	ULONG selected_plan_cbo_dsl_nodes, ULONG memo_groups,
	ULONG memo_group_expressions, ULONG optimization_ms,
	ULLONG optimizer_memory_bytes)
{
	if (nullptr == m_pdslStatsExperimentSnapshot ||
		!GPOS_FTRACE(EopttracePrintDSLRule))
	{
		return;
	}
	FlushDSLCBOEdges(4);

	const std::string experiment =
		JsonEscape(m_pdslStatsExperimentSnapshot->SzId());
	CAutoTrace trace(m_mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"experiment_outcome\","
				   << "\"query_input_context_version\":1,"
				   << "\"engine\":\"pgorca\",\"experiment\":\""
				   << experiment.c_str() << "\",\"optimizer_cost\":"
				   << optimizer_cost << ",\"selected_plan_nodes\":"
				   << selected_plan_nodes
				   << ",\"selected_plan_cbo_dsl_nodes\":"
				   << selected_plan_cbo_dsl_nodes
				   << ",\"selected_plan_has_cbo_dsl_provenance\":"
				   << (0 < selected_plan_cbo_dsl_nodes ? "true" : "false")
				   << ",\"memo_groups\":" << memo_groups
				   << ",\"memo_group_expressions\":"
				   << memo_group_expressions
				   << ",\"cbo_generated_dsl_alternatives\":"
				   << m_ulDSLGeneratedAlternatives
				   << ",\"rule_candidates\":"
				   << m_ulDSLExperimentCandidates
				   << ",\"candidate_trace_version\":2"
				   << ",\"binding_edge_trace_version\":6,\"binding_origin_edges\":" << m_ulDSLBindingOriginEdges
				   << ",\"cost_trace_version\":1,\"cost_candidates\":" << m_ulDSLExperimentCostEvents
				   << ",\"cost_origin_trace_version\":1"
				   << ",\"stats_lifecycle_version\":1,\"stats_lifecycle_events\":" << m_ulDSLStatsLifecycleEvents
				   << ",\"cost_lifecycle_version\":1,\"cost_lifecycle_events\":" << m_ulDSLExperimentCostLifecycleEvents
				   << ",\"cost_progress_version\":1"
				   << ",\"search_check_version\":1,\"search_checks\":" << m_ulDSLExperimentSearchChecks
				   << ",\"candidate_context_encoding\":\"dictionary_v2_hex_chunks\""
				   << ",\"rule_applications\":"
				   << m_ulDSLExperimentApplications
				   << ",\"route_input_version\":2,\"route_inputs\":"
				   << m_ulDSLRouteInputs
				   << ",\"optimization_ms\":" << optimization_ms
				   << ",\"optimizer_memory_bytes\":"
				   << optimizer_memory_bytes
				   << ",\"selected_plan_cbo_dsl_rules\":{";
	BOOL first_rule = true;
	for (const auto &entry : std::map<std::string, ULONG>(
			 m_dsl_selected_plan_rules.begin(),
			 m_dsl_selected_plan_rules.end()))
	{
		if (!first_rule)
		{
			trace.Os() << ",";
		}
		first_rule = false;
		trace.Os() << "\"" << entry.first.c_str() << "\":" << entry.second;
	}
	trace.Os() << "},\"stats_targets\":[";
	BOOL first_target = true;
	for (const auto &target : m_pdslStatsExperimentSnapshot->Targets())
	{
		if (!target.m_inject)
		{
			continue;
		}
		if (!first_target)
		{
			trace.Os() << ",";
		}
		first_target = false;
		const BOOL expression = target.m_relations.empty();
		trace.Os() << "{\"selector_kind\":\""
				   << (expression ? "expression" : "relations")
				   << "\",\"selector\":\""
				   << JsonEscape(expression ? target.m_fingerprint : target.m_relations).c_str()
				   << "\",\"operator\":\"" << JsonEscape(target.m_operator).c_str()
				   << "\",\"fingerprint\":\"" << JsonEscape(target.m_fingerprint).c_str()
				   << "\",\"requested_rows\":" << target.m_rows
				   << ",\"consumed\":"
				   << (m_dsl_stats_consumed_targets.count(&target) > 0 ? "true" : "false")
				   << "}";
	}
	trace.Os() << "]}" << std::endl;
}

void
COptCtxt::TraceDSLRouteInput(const CExpression *expr, ULONG candidateRules)
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
	{
		return;
	}
	GPOS_ASSERT(nullptr != expr);
	FlushDSLRouteOutcome();
	m_pexprDSLRouteInput = expr;
	m_ulDSLRouteSequence = ++m_ulDSLRouteInputs;
	const std::string context =
		CDSLStatsExperimentSnapshot::RouteContext(
			expr, m_pdslStatsExperimentSnapshot, m_ulDSLRouteSequence);
	const std::string key = "route_input_context:" + context;
	auto found = m_dsl_experiment_context_ids.find(key);
	ULONG id;
	if (m_dsl_experiment_context_ids.end() == found)
	{
		id = m_dsl_experiment_context_ids.size() + 1;
		m_dsl_experiment_context_ids.emplace(key, id);
		for (const std::string &record : CDSLStatsExperimentSnapshot::ContextRecords(
				 id, "route_input_context", context))
		{
			CAutoTrace trace(m_mp);
			trace.Os() << record.c_str() << std::endl;
		}
	}
	else
		id = found->second;

	const CGroupExpression *gexpr = expr->Pgexpr();
	CAutoTrace trace(m_mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"rule_route\",\"engine\":\"pgorca\",";
	if (nullptr != m_pdslStatsExperimentSnapshot)
	{
		trace.Os() << "\"experiment\":\""
				   << JsonEscape(m_pdslStatsExperimentSnapshot->SzId()).c_str()
				   << "\",";
	}
	trace.Os() << "\"route_sequence\":" << m_ulDSLRouteSequence
				   << ",\"route_input_context_id\":" << id
				   << ",\"candidate_rules\":" << candidateRules
				   << ",\"memo_version\":" << m_ulDSLMemoVersion;
	if (nullptr != gexpr)
	{
		trace.Os() << ",\"group\":" << gexpr->Pgroup()->Id()
				   << ",\"group_expression\":" << gexpr->Id();
	}
	trace.Os() << "}" << std::endl;
}

void
COptCtxt::RecordDSLRouteOutcome(const CExpression *expr, ULONG stage)
{
	GPOS_ASSERT(stage < 7);
	if (expr == m_pexprDSLRouteInput)
		++m_rgulDSLRouteOutcomes[stage];
}

void
COptCtxt::FlushDSLRouteOutcome()
{
	if (0 == m_ulDSLRouteSequence)
		return;
	ULONG evaluated = 0;
	for (ULONG stage = 0; stage < 7; ++stage)
		evaluated += m_rgulDSLRouteOutcomes[stage];
	CAutoTrace trace(m_mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"rule_route_outcome\","
				   << "\"engine\":\"pgorca\",\"route_sequence\":"
				   << m_ulDSLRouteSequence << ",\"evaluated_rules\":" << evaluated
				   << ",\"match_rejected\":" << m_rgulDSLRouteOutcomes[0]
				   << ",\"constraint_rejected\":" << m_rgulDSLRouteOutcomes[1]
				   << ",\"instantiate_rejected\":" << m_rgulDSLRouteOutcomes[2]
				   << ",\"target_ready\":" << m_rgulDSLRouteOutcomes[3]
				   << ",\"duplicate_target\":" << m_rgulDSLRouteOutcomes[4]
				   << ",\"budget_exhausted\":" << m_rgulDSLRouteOutcomes[5]
				   << ",\"budget_skipped\":" << m_rgulDSLRouteOutcomes[6]
				   << "}" << std::endl;
	m_pexprDSLRouteInput = nullptr;
	m_ulDSLRouteSequence = 0;
	for (ULONG stage = 0; stage < 7; ++stage)
		m_rgulDSLRouteOutcomes[stage] = 0;
}

void
COptCtxt::TraceDSLExperimentCandidate(
	const CDSLRule *prule, const CHAR *placement, const CHAR *status,
	const CExpression *pexprState, const CExpression *pexprSource,
	const CExpression *pexprTarget, const CHAR *bindingPath, ULONG matchUs,
	ULONG constraintUs, ULONG instantiateUs, BOOL applied,
	const CDSLRewriteDecision *decision)
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
	{
		return;
	}
	if (nullptr == m_pdslStatsExperimentSnapshot)
	{
		const CHAR *path =
			m_optimizer_config->GetHint()->SzDSLStatsExperimentPath();
		if (nullptr == path || '\0' == path[0])
		{
			return;
		}
	}
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != placement);
	GPOS_ASSERT(nullptr != status);
	GPOS_ASSERT(nullptr != pexprState);
	GPOS_ASSERT(nullptr != pexprSource);

	const std::string state =
		CDSLStatsExperimentSnapshot::Fingerprint(m_mp, pexprState);
	const std::string source =
		CDSLStatsExperimentSnapshot::Fingerprint(m_mp, pexprSource);
	const CGroupExpression *pgexpr = pexprSource->Pgexpr();
	std::string binding(source);
	if (nullptr != bindingPath)
	{
		binding.append("@").append(bindingPath);
	}
	else if (nullptr != pgexpr)
	{
		binding.append("@g")
			.append(std::to_string(pgexpr->Pgroup()->Id()))
			.append(":e")
			.append(std::to_string(pgexpr->Id()));
	}

	++m_ulDSLExperimentCandidates;
	if (applied)
	{
		++m_ulDSLExperimentApplications;
	}
	std::ostringstream event;
	event << ",\"sequence\":" << ++m_ulDSLExperimentSequence
		  << ",\"state_fingerprint\":\"" << state
		  << "\",\"rule_id\":"
		  << CDSLRuleEngine::Instance()->UlRuleId(prule)
		  << ",\"rule_hash\":\"" << prule->SzIdentity()
		  << "\",\"binding_fingerprint\":\"" << binding
		  << "\",\"source_fingerprint\":\"" << source << "\"";
	if (nullptr != pexprTarget)
	{
		event << ",\"target_fingerprint\":\""
			  << CDSLStatsExperimentSnapshot::Fingerprint(m_mp, pexprTarget)
			  << "\"";
	}
	if (nullptr != pgexpr)
	{
		event << ",\"group\":" << pgexpr->Pgroup()->Id()
			  << ",\"group_expression\":" << pgexpr->Id()
			  << ",\"memo_version\":" << m_ulDSLMemoVersion;
	}
	if (nullptr != bindingPath)
	{
		event << ",\"binding_path\":\"" << bindingPath << "\"";
	}
	event << ",\"placement\":\"" << placement << "\",\"status\":\""
		  << status << "\",\"match_us\":" << matchUs
		  << ",\"constraint_us\":" << constraintUs
		  << ",\"instantiate_us\":" << instantiateUs
		  << ",\"evaluated\":" << (nullptr != decision ? "true" : "false");
	if (nullptr != decision)
	{
		const auto contextReference = [&](const CHAR *field, const std::string &value)
		{
			const std::string key = std::string(field) + ":" + value;
			auto found = m_dsl_experiment_context_ids.find(key);
			ULONG id;
			if (m_dsl_experiment_context_ids.end() == found)
			{
				id = m_dsl_experiment_context_ids.size() + 1;
				m_dsl_experiment_context_ids.emplace(key, id);
				for (const std::string &record :
					 CDSLStatsExperimentSnapshot::ContextRecords(id, field, value))
				{
					CAutoTrace context(m_mp);
					context.Os() << record.c_str() << std::endl;
				}
			}
			else
				id = found->second;
			event << ",\"" << field << "_id\":" << id;
		};
		event << ",\"bound_symbols\":"
			<< (nullptr == decision->Pmodel() ? 0 : decision->Pmodel()->Size());
		if (!decision->InputContext().empty())
			contextReference("input_context", decision->InputContext());
		// RBO runs before cardinality selectors can be resolved against the CBO input.
		const BOOL rboOccurrence = applied && nullptr != bindingPath;
		const auto *experiment = m_pdslStatsExperimentSnapshot;
		if (rboOccurrence && nullptr == experiment)
			experiment = PpendingDSLStatsExperiment();
		const BOOL bindings = nullptr != experiment && experiment->FTemplateBindings() &&
			EdsldecisionReady == decision->Status();
		contextReference("binding_context", CDSLStatsExperimentSnapshot::BindingContext(
			prule, decision->Pmodel(), bindings, pexprTarget, &decision->TargetInputOrigins(),
			rboOccurrence ? pexprState : nullptr));
		if (nullptr != decision->PconFailed())
			event << ",\"failed_constraint\":\""
				<< CDSLConstraintKindTable::SzName(decision->PconFailed()->Edslcon())
				<< "\",\"failed_constraint_index\":" << decision->UlFailedConstraint();
	}
	event << "}";
	if (nullptr == m_pdslStatsExperimentSnapshot)
	{
		m_dsl_pending_experiment_candidates.push_back(event.str());
		return;
	}
	EmitExperimentCandidate(m_mp, m_pdslStatsExperimentSnapshot->SzId(),
						 event.str());
}

void
COptCtxt::TraceDSLExperimentCandidateOutcome(
	const CDSLRule *prule, const CHAR *status, ULONG candidateSequence,
	ULONG memoVersionBefore, const CGroup *group,
	const CGroupExpression *gexpr, ULONG insertionVersionBefore)
{
	if (0 == candidateSequence || nullptr == m_pdslStatsExperimentSnapshot ||
		!GPOS_FTRACE(EopttracePrintDSLRule))
	{
		return;
	}
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != status);
	GPOS_ASSERT(nullptr != group);
	if (0 == std::strcmp(status, "memo_inserted"))
	{
		++m_ulDSLExperimentApplications;
	}

	CAutoTrace trace(m_mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"rule_candidate_outcome\","
				   << "\"engine\":\"pgorca\",\"experiment\":\""
				   << JsonEscape(m_pdslStatsExperimentSnapshot->SzId()).c_str()
				   << "\",\"candidate_sequence\":" << candidateSequence
				   << ",\"rule_id\":"
				   << CDSLRuleEngine::Instance()->UlRuleId(prule)
				   << ",\"rule_hash\":\"" << prule->SzIdentity()
				   << "\",\"status\":\"" << status
				   << "\",\"memo_version_before\":" << memoVersionBefore
				   << ",\"memo_version_at_insertion_start\":" << insertionVersionBefore
				   << ",\"memo_version_after\":" << m_ulDSLMemoVersion
				   << ",\"group\":" << group->Id();
	if (nullptr != gexpr)
	{
		trace.Os() << ",\"group_expression\":" << gexpr->Id();
	}
	trace.Os() << "}" << std::endl;
}


//---------------------------------------------------------------------------
//	@function:
//		COptCtxt::RecordDSLRuleTrace
//
//	@doc:
//		Record an uncompacted DSL rule attempt for query-level diagnostics
//---------------------------------------------------------------------------
void
COptCtxt::RecordDSLRuleTrace(ULONG ulRuleId, ULONG ulStage,
						 ULONG ulBoundSymbols)
{
	GPOS_ASSERT(ulStage < 7);
	SDSLRuleTraceCounters *pcounters =
		m_dsl_rule_trace_counters->Find(&ulRuleId);
	if (nullptr == pcounters)
	{
		pcounters = GPOS_NEW(m_mp) SDSLRuleTraceCounters();
		(void) m_dsl_rule_trace_counters->Insert(
			GPOS_NEW(m_mp) ULONG(ulRuleId), pcounters);
	}
	pcounters->m_stage_attempts[ulStage]++;
	pcounters->m_bound_symbols += ulBoundSymbols;
}

void
COptCtxt::RecordDSLRuleTiming(ULONG ulRuleId, ULONG ulMatchUs,
						  ULONG ulConstraintUs, ULONG ulInstantiateUs)
{
	SDSLRuleTraceCounters *pcounters =
		m_dsl_rule_trace_counters->Find(&ulRuleId);
	if (nullptr == pcounters)
	{
		pcounters = GPOS_NEW(m_mp) SDSLRuleTraceCounters();
		(void) m_dsl_rule_trace_counters->Insert(
			GPOS_NEW(m_mp) ULONG(ulRuleId), pcounters);
	}
	pcounters->m_match_us += ulMatchUs;
	pcounters->m_constraint_us += ulConstraintUs;
	pcounters->m_instantiate_us += ulInstantiateUs;
}

void
COptCtxt::RecordDSLMemoOutcome(const CDSLRule *prule, const CHAR *szOutcome)
{
	if (nullptr == prule || !GPOS_FTRACE(EopttracePrintDSLRule))
		return;
	const ULONG ulRuleId = CDSLRuleEngine::Instance()->UlRuleId(prule);
	SDSLRuleTraceCounters *pcounters = m_dsl_rule_trace_counters->Find(&ulRuleId);
	if (nullptr == pcounters)
	{
		pcounters = GPOS_NEW(m_mp) SDSLRuleTraceCounters();
		(void) m_dsl_rule_trace_counters->Insert(
			GPOS_NEW(m_mp) ULONG(ulRuleId), pcounters);
	}
	if (0 == std::strcmp(szOutcome, "memo_inserted"))
		++pcounters->m_memo_inserted;
	else if (0 == std::strcmp(szOutcome, "memo_duplicate"))
		++pcounters->m_memo_duplicate;
	else if (0 == std::strcmp(szOutcome, "memo_cycle_rejected"))
		++pcounters->m_memo_cycle_rejected;
}

void
COptCtxt::RecordDSLMatchFailure(ULONG ulRuleId, ULONG ulDepth,
							 ULONG ulBoundSymbols, ULONG ulExpected,
							 const CHAR *szActual, ULONG ulRouteSequence)
{
	SDSLRuleTraceCounters *pcounters =
		m_dsl_rule_trace_counters->Find(&ulRuleId);
	if (nullptr == pcounters)
	{
		pcounters = GPOS_NEW(m_mp) SDSLRuleTraceCounters();
		(void) m_dsl_rule_trace_counters->Insert(
			GPOS_NEW(m_mp) ULONG(ulRuleId), pcounters);
	}
	if (!pcounters->m_has_match_failure ||
		ulDepth > pcounters->m_match_failure_depth ||
		(ulDepth == pcounters->m_match_failure_depth &&
		 ulBoundSymbols > pcounters->m_match_failure_bound_symbols))
	{
		pcounters->m_has_match_failure = true;
		pcounters->m_match_failure_depth = ulDepth;
		pcounters->m_match_failure_bound_symbols = ulBoundSymbols;
		pcounters->m_match_failure_expected = ulExpected;
		pcounters->m_match_failure_actual = szActual;
		pcounters->m_match_failure_route_sequence = ulRouteSequence;
	}
}

void
COptCtxt::RecordDSLBindingTiming(ULONG ulElapsedUs, ULONG ulBindings)
{
	++m_ulDSLBindingCalls;
	m_ulDSLBindingBuildUs += ulElapsedUs;
	m_ulDSLBindingsBuilt += ulBindings;
}

void
COptCtxt::RecordDSLCandidateTiming(ULONG ulElapsedUs, ULONG ulCandidates)
{
	++m_ulDSLCandidateCalls;
	m_ulDSLCandidateLookupUs += ulElapsedUs;
	m_ulDSLCandidatesFound += ulCandidates;
}

CColRef *
COptCtxt::PcrDSLCopy(const CGroupExpression *origin, const CDSLOp *slot,
					 CColRef *source)
{
	GPOS_ASSERT(nullptr != origin && nullptr != slot);
	if (m_dsl_copy_origin != origin)
	{
		m_dsl_copy_origin = origin;
		m_dsl_copy_columns.clear();
	}
	auto &copy = m_dsl_copy_columns[slot][source->Id()];
	if (!copy)
		copy = Pcf()->PcrCopy(source);
	return copy;
}

void
COptCtxt::RegisterDSLPendingAlternative(const CExpression *pexpr,
										const CDSLRule *prule,
										const CDSLTargetInputOriginArray &inputOrigins)
{
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != prule);
	m_dsl_pending_alternative_rules[pexpr] = {
		prule, inputOrigins, m_ulDSLExperimentSequence, m_ulDSLMemoVersion};
}

const CDSLRule *
COptCtxt::PdslruleTakePendingAlternative(
	const CExpression *pexpr, CDSLTargetInputOriginArray *inputOrigins,
	ULONG *candidateSequence, ULONG *memoVersion)
{
	GPOS_ASSERT(nullptr != inputOrigins);
	GPOS_ASSERT(nullptr != candidateSequence);
	GPOS_ASSERT(nullptr != memoVersion);
	*candidateSequence = 0;
	*memoVersion = 0;
	auto found = m_dsl_pending_alternative_rules.find(pexpr);
	if (m_dsl_pending_alternative_rules.end() == found)
		return nullptr;
	const CDSLRule *prule = found->second.m_prule;
	*inputOrigins = std::move(found->second.m_input_origins);
	*candidateSequence = found->second.m_ul_candidate_sequence;
	*memoVersion = found->second.m_ul_memo_version;
	m_dsl_pending_alternative_rules.erase(found);
	return prule;
}

void
COptCtxt::RegisterDSLGroupExpressionOrigin(const CGroupExpression *pgexpr,
										 const CDSLRule *prule,
										 const CHAR *szTargetPath,
										 const CHAR *szRelation, const CHAR *outcome,
										 ULONG candidateSequence)
{
	GPOS_ASSERT(nullptr != pgexpr);
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != szTargetPath);
	GPOS_ASSERT(nullptr != szRelation);
	// Equivalent generators are diagnostic alternatives, not selected-plan credit.
	GPOS_ASSERT(nullptr != outcome);
	GPOS_ASSERT(0 == std::strcmp(outcome, "memo_inserted") ||
		0 == std::strcmp(outcome, "memo_duplicate") ||
		0 == std::strcmp(outcome, "memo_rehashed"));
	if (0 != std::strcmp(outcome, "memo_inserted") &&
		(!GPOS_FTRACE(EopttracePrintDSLRule) ||
		 (0 == std::strcmp(outcome, "memo_duplicate") && 0 == m_ulDSLExperimentSequence)))
		return;
	auto &origins = m_dsl_group_expression_origins[pgexpr];
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
		candidateSequence = 0;
	for (const auto &origin : origins)
	{
		if (0 == std::strcmp(origin.m_prule->SzIdentity(), prule->SzIdentity()) &&
			origin.m_target_path == szTargetPath &&
			origin.m_relation == szRelation && origin.m_outcome == outcome &&
			origin.m_candidate_sequence == candidateSequence)
			return;
	}
	origins.push_back({prule, szTargetPath, szRelation, outcome, candidateSequence});
}

const std::vector<SDSLGroupExpressionOrigin> *
COptCtxt::DSLGroupExpressionOrigins(const CGroupExpression *pgexpr) const
{
	const auto found = m_dsl_group_expression_origins.find(pgexpr);
	return m_dsl_group_expression_origins.end() == found ? nullptr : &found->second;
}

void
COptCtxt::MergeDSLGroupExpressionOrigins(const CGroupExpression *from,
	const CGroupExpression *to)
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule) || from == to)
		return;
	const auto *origins = DSLGroupExpressionOrigins(from);
	if (nullptr == origins)
		return;
	// Hash-map rehash preserves references to its values. Keep the old entry
	// for extracted bindings still referring to the duplicate expression.
	for (const auto &origin : *origins)
		RegisterDSLGroupExpressionOrigin(to, origin.m_prule,
			origin.m_target_path.c_str(), origin.m_relation.c_str(), "memo_rehashed",
			origin.m_candidate_sequence);
}

void
COptCtxt::RecordDSLSelectedPlanRule(const CGroupExpression *pgexpr)
{
	for (const CGroupExpression *origin = pgexpr; nullptr != origin;
		 origin = origin->PgexprOrigin())
	{
		const auto *origins = DSLGroupExpressionOrigins(origin);
		if (nullptr != origins)
		{
			for (const auto &producer : *origins)
			{
				if (producer.m_outcome == "memo_inserted")
				{
					++m_dsl_selected_plan_rules[producer.m_prule->SzIdentity()];
					return;
				}
			}
		}
	}
}

void
COptCtxt::FlushDSLCBOEdges(ULONG schema_version)
{
	if (0 == m_ulDSLPendingBindingEdges)
		return;
	GPOS_ASSERT(2 == schema_version || 4 == schema_version);
	// Positional rows are restored to canonical edge dictionaries at the reader
	// boundary. Buffer across candidates so the logger does not synchronously
	// flush one record for every provenance edge.
	CAutoTrace trace(m_mp);
	trace.Os() << "DSL_TRACE {\"kind\":\"rule_edge_batch\",\"engine\":\"pgorca\","
		<< "\"scheduler\":\"cbo\",\"schema_version\":" << schema_version;
	if (4 == schema_version)
		trace.Os() << ",\"first_edge_sequence\":"
			<< m_ulDSLBindingOriginEdges - m_ulDSLPendingBindingEdges + 1;
	trace.Os() << ",\"edges\":[" << m_dsl_pending_binding_edges.str().c_str()
		<< "]}" << std::endl;
	m_dsl_pending_binding_edges.str("");
	m_dsl_pending_binding_edges.clear();
	m_ulDSLPendingBindingEdges = 0;
}

void
COptCtxt::TraceDSLCBOEdge(const CDSLRule *prule,
							 const CExpression *pexprSource, const CHAR *status,
							 const std::string &bindingPath)
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule) ||
		(nullptr != m_pdslStatsExperimentSnapshot && !m_pdslStatsExperimentSnapshot->FTraceRuleEdges()))
		return;
	// Full attempt tracing uses the existing statistics-experiment stream. Keep
	// ordinary diagnostics root/ready-only: their fixed task buffer must also
	// retain the final Memo provenance and rule summaries.
	const BOOL full = 0 != m_ulDSLExperimentSequence;
	if (!full && 0 != std::strcmp(status, "ready_cbo"))
		return;
	std::function<void(const CExpression *, const std::string &)> collect =
		[&](const CExpression *pexpr, const std::string &path) {
			GPOS_CHECK_STACK_SIZE;
			GPOS_CHECK_ABORT;
			// Walk only the extracted binding. Paths remain binding coordinates,
			// not positions in an adapted DSL template.
			for (ULONG i = 0; full && i < pexpr->Arity(); ++i)
				collect((*pexpr)[i], path + "/" + std::to_string(i));
			const auto *origins = DSLGroupExpressionOrigins(pexpr->Pgexpr());
			if (nullptr == origins)
				return;
			const CGroupExpression *pgexpr = pexpr->Pgexpr();
			for (const auto &producer : *origins)
			{
				if (!full && producer.m_outcome != "memo_inserted")
					continue;
				std::ostringstream &row = m_dsl_pending_binding_edges;
				// Paths vary with tree depth. Reserve space for the JSON envelope
				// and fixed fields before the logger can truncate a whole batch.
				const size_t overhead = 512;
				if (m_ulDSLPendingBindingEdges &&
					static_cast<size_t>(row.tellp()) + producer.m_target_path.size() +
						path.size() + overhead >= GPOS_LOG_MESSAGE_BUFFER_SIZE)
					FlushDSLCBOEdges(full ? 4 : 2);
				if (0 != m_ulDSLPendingBindingEdges)
					row << ",";
				if (full)
				{
					GPOS_ASSERT(0 == std::strcmp(status, "match_rejected") ||
						0 == std::strcmp(status, "constraint_rejected") ||
						0 == std::strcmp(status, "instantiate_rejected") ||
						0 == std::strcmp(status, "ready_cbo") ||
						0 == std::strcmp(status, "duplicate") ||
						0 == std::strcmp(status, "budget_exhausted") ||
						0 == std::strcmp(status, "budget_skipped"));
					GPOS_ASSERT(producer.m_relation == "memo_consumes" ||
						producer.m_relation == "input_exposes");
					GPOS_ASSERT(producer.m_outcome == "memo_inserted" ||
						producer.m_outcome == "memo_duplicate" ||
						producer.m_outcome == "memo_rehashed");
					const ULONG relation_id = producer.m_relation == "memo_consumes" ? 0 : 1;
					const ULONG outcome_id = producer.m_outcome == "memo_inserted" ? 0 :
						producer.m_outcome == "memo_duplicate" ? 1 : 2;
					GPOS_ASSERT(0 < m_ulDSLExperimentSequence &&
						0 < producer.m_candidate_sequence);
					row << "[" << m_ulDSLExperimentSequence << ","
						<< producer.m_candidate_sequence << ",\""
						<< producer.m_target_path.c_str() << "\",\"" << path.c_str()
						<< "\"," << pgexpr->Pgroup()->Id()
						<< "," << pgexpr->Id() << "," << relation_id << ","
						<< outcome_id << "]";
					++m_ulDSLBindingOriginEdges;
				}
				else
				{
					row << "[\"" << producer.m_prule->SzIdentity() << "\",\""
						<< prule->SzIdentity() << "\",\"" << producer.m_target_path.c_str()
						<< "\",\"" << path.c_str() << "\",\"" << status << "\","
						<< m_ulDSLExperimentSequence << "," << producer.m_candidate_sequence << ","
						<< ++m_ulDSLBindingOriginEdges << "," << pgexpr->Pgroup()->Id()
						<< "," << pgexpr->Id() << ",\"" << producer.m_relation.c_str()
						<< "\",\"" << producer.m_outcome.c_str() << "\"]";
				}
				++m_ulDSLPendingBindingEdges;
				if (4096 == m_ulDSLPendingBindingEdges)
					FlushDSLCBOEdges(full ? 4 : 2);
			}
		};
	collect(pexprSource, bindingPath);
	if (!full)
		FlushDSLCBOEdges(2);
}

void
COptCtxt::RecordDSLRuleBudgetSkip(ULONG ulRuleId)
{
	const ULONG ulBudgetSkippedStage = 6;
	if (FMarkDSLTraceEvent(ulRuleId, ulBudgetSkippedStage))
	{
		RecordDSLRuleTrace(ulRuleId, ulBudgetSkippedStage, 0);
	}
}

BOOL
COptCtxt::FDSLAlternativeBudgetExhausted(ULONG ulRuleId,
									 const SDSLRulePolicy *policy,
									 ULONG ulNodeId)
{
	const ULONG ulMax =
		m_optimizer_config->GetHint()->UlDSLRuleMaxAlternatives();
	if ((0 != ulMax && m_ulDSLGeneratedAlternatives >= ulMax) ||
		(nullptr != policy && 0 != policy->m_ulBudgetPerQuery &&
		 m_ulDSLGeneratedAlternatives >= policy->m_ulBudgetPerQuery))
	{
		return true;
	}

	const ULONG ulMaxPerRule =
		m_optimizer_config->GetHint()->UlDSLRuleMaxAlternativesPerRule();
	if (!ulMaxPerRule && (!policy || (!policy->m_ulBudgetPerRule && !policy->m_ulBudgetPerNode)))
		return false;
	ULONG *pulGenerated =
		m_dsl_generated_alternatives_by_rule->Find(&ulRuleId);
	if (nullptr != pulGenerated &&
		((0 != ulMaxPerRule && *pulGenerated >= ulMaxPerRule) ||
		 (nullptr != policy && 0 != policy->m_ulBudgetPerRule &&
		  *pulGenerated >= policy->m_ulBudgetPerRule)))
	{
		return true;
	}
	if (nullptr != policy && 0 != policy->m_ulBudgetPerNode &&
		gpos::ulong_max != ulNodeId)
	{
		auto rule = m_dsl_generated_alternatives_by_node_rule.find(ulRuleId);
		if (m_dsl_generated_alternatives_by_node_rule.end() != rule)
		{
			auto node = rule->second.find(ulNodeId);
			if (rule->second.end() != node &&
				node->second >= policy->m_ulBudgetPerNode)
			{
				return true;
			}
		}
	}
	return false;
}

BOOL
COptCtxt::FReserveDSLAlternative(ULONG ulRuleId,
							 const SDSLRulePolicy *policy,
							 ULONG ulNodeId)
{
	if (FDSLAlternativeBudgetExhausted(ulRuleId, policy, ulNodeId))
	{
		return false;
	}

	ULONG *pulGenerated =
		m_dsl_generated_alternatives_by_rule->Find(&ulRuleId);
	if (nullptr == pulGenerated)
	{
		(void) m_dsl_generated_alternatives_by_rule->Insert(
			GPOS_NEW(m_mp) ULONG(ulRuleId), GPOS_NEW(m_mp) ULONG(1));
	}
	else
	{
		(*pulGenerated)++;
	}
	m_ulDSLGeneratedAlternatives++;
	if (nullptr != policy && 0 != policy->m_ulBudgetPerNode &&
		gpos::ulong_max != ulNodeId)
	{
		++m_dsl_generated_alternatives_by_node_rule[ulRuleId][ulNodeId];
	}
	return true;
}


//---------------------------------------------------------------------------
//	@function:
//		COptCtxt::PoctxtCreate
//
//	@doc:
//		Factory method for optimizer context
//
//---------------------------------------------------------------------------
COptCtxt *
COptCtxt::PoctxtCreate(CMemoryPool *mp, CMDAccessor *md_accessor,
					   IConstExprEvaluator *pceeval,
					   COptimizerConfig *optimizer_config)
{
	GPOS_ASSERT(nullptr != optimizer_config);

	// CONSIDER:  - 1/5/09; allocate column factory out of given mem pool
	// instead of having it create its own;
	CColumnFactory *col_factory = GPOS_NEW(mp) CColumnFactory;

	COptCtxt *poctxt = nullptr;
	{
		// safe handling of column factory; since it owns a pool that would be
		// leaked if below allocation fails
		CAutoP<CColumnFactory> a_pcf;
		a_pcf = col_factory;
		a_pcf.Value()->Initialize();

		poctxt = GPOS_NEW(mp)
			COptCtxt(mp, col_factory, md_accessor, pceeval, optimizer_config);

		// detach safety
		(void) a_pcf.Reset();
	}
	return poctxt;
}


//---------------------------------------------------------------------------
//	@function:
//		COptCtxt::FAllEnforcersEnabled
//
//	@doc:
//		Return true if all enforcers are enabled
//
//---------------------------------------------------------------------------
BOOL
COptCtxt::FAllEnforcersEnabled()
{
	BOOL fEnforcerDisabled =
		GPOS_FTRACE(EopttraceDisableMotions) ||
		GPOS_FTRACE(EopttraceDisableMotionBroadcast) ||
		GPOS_FTRACE(EopttraceDisableMotionGather) ||
		GPOS_FTRACE(EopttraceDisableMotionHashDistribute) ||
		GPOS_FTRACE(EopttraceDisableMotionRandom) ||
		GPOS_FTRACE(EopttraceDisableMotionRountedDistribute) ||
		GPOS_FTRACE(EopttraceDisableSort) ||
		GPOS_FTRACE(EopttraceDisableSpool) ||
		GPOS_FTRACE(EopttraceDisablePartPropagation);

	return !fEnforcerDisabled;
}

void
COptCtxt::AddPartForScanId(ULONG scanid, ULONG index)
{
	CBitSet *parts = m_scanid_to_part_map->Find(&scanid);
	if (nullptr == parts)
	{
		parts = GPOS_NEW(m_mp) CBitSet(m_mp);
		m_scanid_to_part_map->Insert(GPOS_NEW(m_mp) ULONG(scanid), parts);
	}
	parts->ExchangeSet(index);
}

const SPartSelectorInfoEntry *
COptCtxt::GetPartSelectorInfo(ULONG selector_id) const
{
	return m_part_selector_info->Find(&selector_id);
}

BOOL
COptCtxt::AddPartSelectorInfo(ULONG selector_id, SPartSelectorInfoEntry *entry)
{
	ULONG *key = GPOS_NEW(m_mp) ULONG(selector_id);

	/*
	 * Selector ids come from a monotone counter and are therefore unique,
	 * so skip the duplicate-key scan: enforcers can be appended a huge
	 * number of times (e.g. many-branch UNION ALL under a partition-key
	 * join), and Insert()'s linear probe would make registration quadratic.
	 */
	m_part_selector_info->InsertUnique(key, entry);
	return true;
}
