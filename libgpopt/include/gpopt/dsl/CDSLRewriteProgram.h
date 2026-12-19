//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRewriteProgram.h
//
//	@doc:
//		Deterministic, memo-free scheduler for rules placed in DSL RBO phases.
//		It rewrites CExpression directly with copy-on-write ancestor rebuilding;
//		all matching, constraints and target construction remain in the shared
//		CDSLRuleEngine evaluation kernel.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLRewriteProgram_H
#define GPOPT_CDSLRewriteProgram_H

#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "gpos/base.h"
#include "gpos/utils.h"

#include "gpopt/dsl/CDSLPolicy.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

class CDSLRewriteProgram
{
private:
	struct SStep
	{
		CExpression *parent;  // borrowed from the current root
		ULONG child;
	};
	using Path = std::vector<SStep>;

	using RuleList = std::vector<const CDSLRule *>;

	// Both caches retain immutable expressions. Hashes only reject mismatches.
	struct SExpressionKey
	{
		CExpression *expr;
		ULONG fingerprint;

		explicit SExpressionKey(CExpression *expr)
			: expr(expr), fingerprint(CExpression::HashValue(expr))
		{
		}

		bool operator==(const SExpressionKey &other) const
		{
			return fingerprint == other.fingerprint && expr->Matches(other.expr);
		}
	};

	using Lineage = std::vector<SExpressionKey>;
	using SFiredEntry = std::pair<const CDSLRule *, SExpressionKey>;

	struct SFiredHash
	{
		size_t operator()(const SFiredEntry &entry) const
		{
			return CombineHashes(HashPtr(entry.first), entry.second.fingerprint);
		}
	};

	struct SNodeProducer
	{
		const CDSLRule *m_prule = nullptr;
		std::string m_target_path;
		const CHAR *m_relation = nullptr;
	};

	CMemoryPool *m_mp;
	const CDSLRuleEngine *m_pengine;
	const CDSLPolicySnapshot *m_psnapshot;
	// Borrowed query output/order requirements. A replacement may remove
	// pass-through columns, but the complete rewritten tree must retain these.
	const CColRefSet *m_pcrsRequired;
	std::unordered_set<SFiredEntry, SFiredHash> m_fired;
	std::unordered_map<std::string, Lineage> m_lineages;
	// Trace-only owner of each node in the current instantiated RBO tree.
	std::unordered_map<std::string, SNodeProducer> m_node_producers;
	std::unordered_map<const CDSLRule *, ULONG> m_ruleApplications;
	std::unordered_map<std::string, ULONG> m_nodeRuleApplications;
	ULONG m_ulApplications;
	ULONG m_ulApplicableAlternatives;
	ULONG m_ulAddedNodes;
	ULONG m_ulHardSteps;
	ULONG m_ulHardAddedNodes;
	BOOL m_fHardBudgetExhausted;

	static std::string StrPath(const Path &path);
	CExpression *PexprReplace(CExpression *pexprRoot, const Path &path,
							  CExpression *pexprReplacement) const;
	static ULONG UlNodes(CExpression *pexpr);
	const CHAR *SzSafetyFailure(const SDSLRulePolicy &policy,
								 CExpression *pexprSource,
								 CExpression *pexprTarget) const;
	const CHAR *SzRootSafetyFailure(CExpression *pexprSourceRoot,
									 CExpression *pexprTargetRoot) const;
	void TraceObservedEdge(const std::string &bindingPath, const CDSLRule *prule,
						   CExpression *pexprSource) const;
	void RecordTargetNodes(const std::string &path, const CDSLRule *prule,
						 CExpression *pexprTarget,
						 const std::string &targetPath,
						 const CDSLTargetInputOriginArray &inputOrigins);
	void DiscardTargetNodes(const std::string &prefix);
	BOOL FCandidate(const CDSLRuleArray *pdrgCandidates,
					const CDSLRule *prule) const;
	BOOL FBudgetAvailable(const std::string &nodeKey, const CDSLRule *rule,
						  const SDSLRulePolicy &policy) const;
	void ReserveBudget(const std::string &nodeKey, const CDSLRule *rule,
					   const SDSLRulePolicy &policy, ULONG addedNodes);
	void ObserveReadyAlternatives(
		const Path &path, const std::string &bindingPath, CExpression *pexprRoot,
		CExpression *pexprSource,
		const CDSLRule *pruleSelected, const RuleList &ordered,
		const CDSLRuleArray *candidates, ULONG ulFirst);

	BOOL FApplyAtNode(const RuleList &ordered, const Path &path,
					  CExpression *root, CExpression *source, CExpression **newRoot);
	BOOL FRunPass(const RuleList &rules, EDslRuleOrder order, CExpression **root);
	void RunPhase(EDslRulePhase phase, CExpression **ppexprRoot);

public:
	CDSLRewriteProgram(const CDSLRewriteProgram &) = delete;

	CDSLRewriteProgram(CMemoryPool *mp, const CDSLRuleEngine *pengine,
					   const CDSLPolicySnapshot *psnapshot,
					   const CColRefSet *pcrsRequired = nullptr,
					   ULONG ulHardSteps = 10000,
					   ULONG ulHardAddedNodes = 100000);
	~CDSLRewriteProgram();

	// Caller retains pexpr and owns the returned reference. With no RBO rules
	// this is an exact AddRef pass-through.
	CExpression *PexprRewrite(CExpression *pexpr);

	ULONG UlApplications() const { return m_ulApplications; }
	ULONG UlApplicableAlternatives() const
	{
		return m_ulApplicableAlternatives;
	}
	ULONG UlAddedNodes() const { return m_ulAddedNodes; }
	BOOL FHardBudgetExhausted() const { return m_fHardBudgetExhausted; }
};
}  // namespace gpopt

#endif  // !GPOPT_CDSLRewriteProgram_H
