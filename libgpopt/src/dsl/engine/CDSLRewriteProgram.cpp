//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRewriteProgram.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRewriteProgram.h"
#include "../CDSLExpressionTree.h"

#include <algorithm>
#include <functional>
#include <optional>

#include "gpos/common/CAutoRef.h"
#include "gpos/error/CAutoTrace.h"
#include "gpopt/base/COptCtxt.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

CDSLRewriteProgram::CDSLRewriteProgram(
	CMemoryPool *mp, const CDSLRuleEngine *pengine,
	const CDSLPolicySnapshot *psnapshot, const CColRefSet *pcrsRequired,
	ULONG ulHardSteps,
	ULONG ulHardAddedNodes)
	: m_mp(mp),
	  m_pengine(pengine),
	  m_psnapshot(psnapshot),
	  m_pcrsRequired(pcrsRequired),
	  m_ulApplications(0),
	  m_ulApplicableAlternatives(0),
	  m_ulAddedNodes(0),
	  m_ulHardSteps(ulHardSteps),
	  m_ulHardAddedNodes(ulHardAddedNodes),
	  m_fHardBudgetExhausted(false)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pengine);
	GPOS_ASSERT(nullptr != psnapshot);
}

CDSLRewriteProgram::~CDSLRewriteProgram()
{
	for (const auto &entry : m_fired)
		entry.second.expr->Release();
	for (const auto &lineage : m_lineages)
		for (const auto &entry : lineage.second)
			entry.expr->Release();
}

std::string
CDSLRewriteProgram::StrPath(const Path &path)
{
	std::string result("r");
	for (const auto &step : path)
		result.append("/").append(std::to_string(step.child));
	return result;
}

CExpression *
CDSLRewriteProgram::PexprReplace(CExpression *root, const Path &path,
								 CExpression *target) const
{
	for (const auto &step : path)
	{
		if (root != step.parent || step.child >= root->Arity())
			return nullptr;
		root = (*root)[step.child];
	}

	target->AddRef();
	for (auto it = path.rbegin(); it != path.rend(); ++it)
	{
		auto *parent = dsltree::PexprWithChild(m_mp, it->parent, it->child, target);
		GPOS_ASSERT((*parent)[it->child] == target);
		target = parent;
	}
	return target;
}

ULONG
CDSLRewriteProgram::UlNodes(CExpression *pexpr)
{
	ULONG count = 0;
	std::vector<CExpression *> stack;
	stack.push_back(pexpr);
	while (!stack.empty())
	{
		CExpression *current = stack.back();
		stack.pop_back();
		++count;
		for (ULONG child = 0; child < current->Arity(); ++child)
			stack.push_back((*current)[child]);
	}
	return count;
}

const CHAR *
CDSLRewriteProgram::SzSafetyFailure(const SDSLRulePolicy &policy,
									CExpression *pexprSource,
									CExpression *pexprTarget) const
{
	if (!pexprSource->Pop()->FLogical() || !pexprTarget->Pop()->FLogical())
		return "non_logical_boundary";
	if (!pexprSource->DeriveOuterReferences()->ContainsAll(
			pexprTarget->DeriveOuterReferences()))
		return "outer_references_expanded";
	COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
	if (nullptr != poctxt && poctxt->FDMLQuery())
		return "dml_boundary";
	if (nullptr != poctxt && poctxt->HasVolatileFunc())
		return "volatile_query";
	if (EdsleffectChangesJoinGraph == policy.m_edsleffect &&
		EdslphasePreJoin != policy.m_edslphase)
		return "join_graph_change_outside_pre_join";
	return nullptr;
}

const CHAR *
CDSLRewriteProgram::SzRootSafetyFailure(CExpression *pexprSourceRoot,
									CExpression *pexprTargetRoot) const
{
	if (nullptr != m_pcrsRequired &&
		!pexprTargetRoot->DeriveOutputColumns()->ContainsAll(m_pcrsRequired))
		return "required_output_columns_removed";
	if (!pexprSourceRoot->DeriveOuterReferences()->ContainsAll(
			pexprTargetRoot->DeriveOuterReferences()))
		return "root_outer_references_expanded";
	return nullptr;
}

void
CDSLRewriteProgram::TraceObservedEdge(const std::string &bindingPath,
									  const CDSLRule *prule,
									  CExpression *pexprSource) const
{
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
		return;
	auto producer = m_node_producers.find(bindingPath);
	if (m_node_producers.end() == producer)
		return;

	CAutoTrace trace(m_mp);
	IOstream &os = trace.Os();
	os << "DSL_TRACE {\"kind\":\"rule_edge\",\"engine\":\"pgorca\","
		   "\"scheduler\":\"rbo\",\"src_rule\":\""
	   << producer->second.m_prule->SzIdentity() << "\",\"dst_rule\":\""
	   << prule->SzIdentity() << "\",\"target_path\":\""
	   << producer->second.m_target_path.c_str()
	   << "\",\"src_target_path\":\""
	   << producer->second.m_target_path.c_str()
	   << "\",\"dst_source_path\":\"r"
	   << "\",\"path_kind\":\"instantiated_expression\","
		  "\"binding_path\":\""
	   << bindingPath.c_str() << "\",\"source_fingerprint\":"
	   << CExpression::HashValue(pexprSource)
	   << ",\"evidence\":\"runtime_observed\",\"relation\":\""
	   << producer->second.m_relation << "\"}"
	   << std::endl;
}

void
CDSLRewriteProgram::RecordTargetNodes(
	const std::string &path, const CDSLRule *prule, CExpression *pexprTarget,
	const std::string &targetPath,
	const CDSLTargetInputOriginArray &inputOrigins)
{
	for (const SDSLTargetInputOrigin &input : inputOrigins)
	{
		if (input.m_expression_path == targetPath)
		{
			m_node_producers[path] = {
				prule, input.m_template_path, "input_exposes"};
			return;
		}
	}
	if (pexprTarget->Pop()->FLogical())
		m_node_producers[path] = {
			prule, targetPath, "followed_by"};
	for (ULONG child = 0; child < pexprTarget->Arity(); ++child)
	{
		const auto suffix = "/" + std::to_string(child);
		RecordTargetNodes(path + suffix, prule, (*pexprTarget)[child],
						  targetPath + suffix, inputOrigins);
	}
}

void
CDSLRewriteProgram::DiscardTargetNodes(const std::string &prefix)
{
	for (auto producer = m_node_producers.begin();
		 producer != m_node_producers.end();)
	{
		const std::string &candidate = producer->first;
		if (candidate == prefix ||
			(candidate.size() > prefix.size() &&
			 candidate.compare(0, prefix.size(), prefix) == 0 &&
			 '/' == candidate[prefix.size()]))
			producer = m_node_producers.erase(producer);
		else
			++producer;
	}
}

// Snapshot positions carry priority and the tie-break order of the rule library.
struct CDSLRewriteProgram::SRulePass
{
	const std::vector<const CDSLRule *> &rules;
	using Entry = std::pair<const CDSLRule *, ULONG>;
	std::vector<Entry> indexed;
	bool sorted = false;
	std::vector<ULONG> direct;
	std::vector<ULONG> selected;

	explicit SRulePass(const std::vector<const CDSLRule *> &rules) : rules(rules) {}

	void Select(const CDSLRuleArray &matches)
	{
		// Programmatic rules can be absent from the process-wide trie.
		selected = direct;
		if (indexed.empty() || !matches.Size())
			return;
		auto byRule = [](const Entry &a, const Entry &b) {
			return std::less<const CDSLRule *>{}(a.first, b.first);
		};
		if (!sorted)
		{
			std::sort(indexed.begin(), indexed.end(), byRule);
			sorted = true;
		}
		for (ULONG i = 0; i < matches.Size(); ++i)
		{
			auto range = std::equal_range(indexed.begin(), indexed.end(),
										  Entry{matches[i], 0}, byRule);
			for (auto it = range.first; it != range.second; ++it)
				selected.push_back(it->second);
		}
		std::sort(selected.begin(), selected.end());
	}
};

BOOL
CDSLRewriteProgram::FBudgetAvailable(const std::string &nodeKey,
									 const CDSLRule *rule,
									 const SDSLRulePolicy &policy) const
{
	if (m_fHardBudgetExhausted ||
		(0 != policy.m_ulBudgetPerQuery && m_ulApplications >= policy.m_ulBudgetPerQuery))
		return false;
	if (0 != policy.m_ulBudgetPerRule)
	{
		auto found = m_ruleApplications.find(rule);
		if (found != m_ruleApplications.end() && found->second >= policy.m_ulBudgetPerRule)
			return false;
	}
	if (0 == policy.m_ulBudgetPerNode)
		return true;
	auto found = m_nodeRuleApplications.find(nodeKey);
	return found == m_nodeRuleApplications.end() || found->second < policy.m_ulBudgetPerNode;
}

void
CDSLRewriteProgram::ReserveBudget(const std::string &nodeKey, const CDSLRule *rule,
								  const SDSLRulePolicy &policy, ULONG addedNodes)
{
	++m_ulApplications;
	if (0 != policy.m_ulBudgetPerRule)
		++m_ruleApplications[rule];
	if (!nodeKey.empty())
		++m_nodeRuleApplications[nodeKey];
	m_ulAddedNodes += addedNodes;
	if ((0 != m_ulHardSteps && m_ulApplications >= m_ulHardSteps) ||
		(0 != m_ulHardAddedNodes && m_ulAddedNodes >= m_ulHardAddedNodes))
		m_fHardBudgetExhausted = true;
}

void
CDSLRewriteProgram::ObserveReadyAlternatives(
	const Path &path, const std::string &bindingPath, CExpression *pexprRoot,
	CExpression *pexprSource, const CDSLRule *pruleSelected,
	const SRulePass &pass, ULONG first)
{
	// This is validation telemetry, not search. With tracing disabled the RBO
	// retains its first-applicable cost and evaluates no losing alternatives.
	if (!GPOS_FTRACE(EopttracePrintDSLRule))
	{
		return;
	}

	for (ULONG i = first; i < pass.selected.size(); ++i)
	{
		const auto *prule = pass.rules[pass.selected[i]];
		const SDSLRulePolicy &policy = m_psnapshot->Policy(prule);
		auto decision = m_pengine->Evaluate(
			m_mp, prule, pexprSource, true /*fingerprint*/);
		if (EdsldecisionReady != decision.Status())
		{
			continue;
		}

		CExpression *pexprTarget = decision.PexprTarget();
		if (nullptr != SzSafetyFailure(policy, pexprSource, pexprTarget))
		{
			continue;
		}

		CExpression *pexprShadowRoot =
			PexprReplace(pexprRoot, path, pexprTarget);
		if (nullptr == pexprShadowRoot ||
			nullptr != SzRootSafetyFailure(pexprRoot, pexprShadowRoot))
		{
			CRefCount::SafeRelease(pexprShadowRoot);
			continue;
		}

		m_pengine->TraceRBOOutcome(
			m_mp, prule, &policy, &decision, pexprSource, pexprTarget,
			"applicable_rbo", "source_replaced_by_prior_rule", pruleSelected,
			pexprRoot, bindingPath.c_str());
		m_ulApplicableAlternatives++;
		pexprShadowRoot->Release();
	}
}

BOOL
CDSLRewriteProgram::FApplyAtNode(SRulePass &pass,
								 const Path &path, CExpression *pexprRoot,
								 CExpression *pexprSource,
								 CExpression **ppexprNewRoot)
{
	GPOS_ASSERT(nullptr != pexprSource);
	GPOS_ASSERT(nullptr != pexprRoot);
	GPOS_ASSERT(nullptr != ppexprNewRoot);
	*ppexprNewRoot = nullptr;
	if (m_fHardBudgetExhausted || !pexprSource->Pop()->FLogical())
		return false;

	CAutoRef<CDSLRuleArray> candidates(m_pengine->PdrgpruleCandidates(
		m_mp, pexprSource->Pop()->Eopid(), pexprSource,
		false /*fFilterCBO: this scheduler applies its own RBO snapshot*/));
	pass.Select(*candidates.Value());
	if (pass.selected.empty())
		return false;
	const auto bindingPath = StrPath(path);
	std::optional<SExpressionKey> source;
	Lineage *lineage = nullptr;
	for (ULONG i = 0; i < pass.selected.size(); ++i)
	{
		const auto *prule = pass.rules[pass.selected[i]];
		const SDSLRulePolicy &policy = m_psnapshot->Policy(prule);
		std::string nodeKey;
		if (!policy.m_fFixpoint || 0 != policy.m_ulBudgetPerNode)
			nodeKey = bindingPath + "@" + prule->SzIdentity();
		if (!policy.m_fFixpoint && m_nodeRuleApplications.count(nodeKey))
			continue;

		if (!source)
			source.emplace(pexprSource);
		if (!m_fired.emplace(prule, *source).second)
		{
			m_pengine->TraceRBOOutcome(m_mp, prule, &policy, nullptr, pexprSource,
									 nullptr, "fired_cache_skipped", nullptr);
			continue;
		}
		pexprSource->AddRef();
		if (nullptr == lineage)
		{
			lineage = &m_lineages[bindingPath];
			if (std::find(lineage->begin(), lineage->end(), *source) == lineage->end())
			{
				lineage->push_back(*source);
				pexprSource->AddRef();
			}
		}
		auto decision = m_pengine->Evaluate(
			m_mp, prule, pexprSource, GPOS_FTRACE(EopttracePrintDSLRule) /* trace fingerprints */);
		if (EdsldecisionReady != decision.Status())
		{
			const CHAR *status = "instantiate_rejected";
			if (EdsldecisionMatchRejected == decision.Status())
				status = "match_rejected";
			else if (EdsldecisionConstraintRejected == decision.Status())
				status = "constraint_rejected";
			else if (EdsldecisionDuplicate == decision.Status())
				status = "duplicate";
			m_pengine->TraceRBOOutcome(m_mp, prule, &policy, &decision, pexprSource,
									 decision.PexprTarget(), status, nullptr,
									 nullptr, pexprRoot, bindingPath.c_str());
			continue;
		}

		CExpression *pexprTarget = decision.PexprTarget();
		const CHAR *safetyFailure =
			SzSafetyFailure(policy, pexprSource, pexprTarget);
		if (nullptr != safetyFailure)
		{
			m_pengine->TraceRBOOutcome(m_mp, prule, &policy, &decision, pexprSource,
									 pexprTarget, "safety_rejected", safetyFailure);
			continue;
		}
		const SExpressionKey target(pexprTarget);
		if (std::find(lineage->begin(), lineage->end(), target) != lineage->end())
		{
			m_pengine->TraceRBOOutcome(m_mp, prule, &policy, &decision, pexprSource,
									 pexprTarget, "cycle_rejected",
									 "target_seen_in_lineage");
			continue;
		}
		const ULONG sourceNodes = UlNodes(pexprSource);
		const ULONG targetNodes = UlNodes(pexprTarget);
		const ULONG addedNodes = targetNodes > sourceNodes
			? targetNodes - sourceNodes
			: 0;
		if (!FBudgetAvailable(nodeKey, prule, policy) ||
			(0 != m_ulHardAddedNodes &&
			 addedNodes > m_ulHardAddedNodes - m_ulAddedNodes))
		{
			m_pengine->TraceRBOOutcome(m_mp, prule, &policy, &decision, pexprSource,
									 pexprTarget, "budget_skipped", nullptr,
									 nullptr, pexprRoot, bindingPath.c_str());
			continue;
		}

		CExpression *pexprNewRoot =
			PexprReplace(pexprRoot, path, pexprTarget);
		if (nullptr == pexprNewRoot)
		{
			m_pengine->TraceRBOOutcome(
				m_mp, prule, &policy, &decision, pexprSource, nullptr,
				"safety_rejected", "replacement_path_invalid");
			continue;
		}
		const CHAR *rootSafetyFailure =
			SzRootSafetyFailure(pexprRoot, pexprNewRoot);
		if (nullptr != rootSafetyFailure)
		{
			m_pengine->TraceRBOOutcome(
				m_mp, prule, &policy, &decision, pexprSource, pexprTarget,
				"safety_rejected", rootSafetyFailure);
			pexprNewRoot->Release();
			continue;
		}

		lineage->push_back(target);
		pexprTarget->AddRef();
		ReserveBudget(nodeKey, prule, policy, addedNodes);
		TraceObservedEdge(bindingPath, prule, pexprSource);
		if (GPOS_FTRACE(EopttracePrintDSLRule))
		{
			DiscardTargetNodes(bindingPath);
			RecordTargetNodes(bindingPath, prule, pexprTarget, "r",
							  decision.TargetInputOrigins());
		}
		m_pengine->TraceRBOOutcome(m_mp, prule, &policy, &decision, pexprSource,
								 pexprTarget, "applied_rbo",
								 "source_alternative_replaced", nullptr, pexprRoot,
								 bindingPath.c_str());
		ObserveReadyAlternatives(path, bindingPath, pexprRoot, pexprSource,
								 prule, pass, i + 1);
		decision.PublishSharedInputs();
		*ppexprNewRoot = pexprNewRoot;
		return true;
	}
	return false;
}

BOOL
CDSLRewriteProgram::FRunPass(SRulePass &pass, EDslRuleOrder order,
							  CExpression **root)
{
	if (pass.indexed.empty() && pass.direct.empty())
		return false;

	const BOOL bottomUp = EdslorderBottomUp == order;
	BOOL changed = false;
	Path path;
	auto *node = *root;
	ULONG next = 0;
	while (!m_fHardBudgetExhausted)
	{
		GPOS_CHECK_ABORT;
		// Top-down tries a node on entry, bottom-up after its last child.
		const bool visit = bottomUp ? next == node->Arity() : next == 0;
		CExpression *replacement = nullptr;
		if (visit && FApplyAtNode(pass, path, *root, node, &replacement))
		{
			// The replacement rebuilt all ancestors. Rebind before releasing them.
			node = replacement;
			for (auto &step : path)
			{
				step.parent = node;
				node = (*node)[step.child];
			}
			(*root)->Release();
			*root = replacement;
			changed = true;
			next = 0;
		}
		else if (next < node->Arity())
		{
			path.push_back({node, next});
			node = (*node)[next];
			next = 0;
		}
		else if (!path.empty())
		{
			node = path.back().parent;
			next = path.back().child + 1;
			path.pop_back();
		}
		else
			break;
	}
	return changed;
}

void
CDSLRewriteProgram::RunPhase(EDslRulePhase phase, CExpression **root)
{
	const auto &rules = m_psnapshot->RboRules(phase);
	if (rules.empty())
		return;
	SRulePass topDown(rules), bottomUp(rules);
	for (ULONG i = 0; i < rules.size(); ++i)
	{
		const auto order = m_psnapshot->Policy(rules[i]).m_edslorder;
		auto &pass = order == EdslorderTopDown ? topDown : bottomUp;
		if (m_pengine->UlRuleId(rules[i]))
			pass.indexed.emplace_back(rules[i], i);
		else
			pass.direct.push_back(i);
	}

	BOOL changed;
	do
	{
		changed = FRunPass(topDown, EdslorderTopDown, root);
		changed = FRunPass(bottomUp, EdslorderBottomUp, root) || changed;
	} while (changed && !m_fHardBudgetExhausted);
}

CExpression *
CDSLRewriteProgram::PexprRewrite(CExpression *pexpr)
{
	GPOS_ASSERT(nullptr != pexpr);
	pexpr->AddRef();
	CExpression *pexprResult = pexpr;
	RunPhase(EdslphaseNormalize, &pexprResult);
	RunPhase(EdslphasePreJoin, &pexprResult);
	RunPhase(EdslphaseCleanup, &pexprResult);
	return pexprResult;
}
