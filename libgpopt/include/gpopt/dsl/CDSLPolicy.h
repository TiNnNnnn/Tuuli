//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLPolicy.h
//
//	@doc:
//		External scheduling policy and the immutable per-query snapshot compiled
//		from it.  Policy is keyed by canonical rule identity, never by private
//		rule-file line number.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLPolicy_H
#define GPOPT_CDSLPolicy_H

#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

#include "gpos/base.h"
#include "gpos/common/CRefCount.h"
#include "gpos/string/CWStringDynamic.h"

#include "gpopt/dsl/CDSLRuleLoader.h"

namespace gpopt
{
using namespace gpos;

enum EDslRulePlacement
{
	EdslplacementRBO,
	EdslplacementCBO,
	EdslplacementAuto,
	EdslplacementRejected
};

enum EDslRulePhase
{
	EdslphaseNormalize,
	EdslphasePreJoin,
	EdslphaseCleanup,
	EdslphaseExplore
};

enum EDslRuleEffect
{
	EdsleffectChangesJoinGraph,
	EdsleffectPreservesJoinGraph,
	EdsleffectJoinReordering
};

enum EDslRuleOrder
{
	EdslorderTopDown,
	EdslorderBottomUp
};

struct SDSLRulePolicy
{
	CHAR m_szRuleIdentity[17];
	ULONG m_ulRuleId = 0;  // Assigned at snapshot compilation, before scheduling.
	BOOL m_fEnabled;
	EDslRulePlacement m_edslplacement;
	EDslRulePhase m_edslphase;
	EDslRuleEffect m_edsleffect;
	INT m_iPriority;
	EDslRuleOrder m_edslorder;
	BOOL m_fFixpoint;
	ULONG m_ulBudgetPerNode;
	ULONG m_ulBudgetPerRule;
	ULONG m_ulBudgetPerQuery;
	// Optional search preferences, never equivalence premises.
	std::optional<BOOL> m_externalCorrelatedApply;
	std::optional<BOOL> m_simpleInnerEquality;
	BOOL m_requireInputStats = false;
	BOOL m_statsOnlyIfHashable = false;
	ULONG m_minInnerOuterRatio = 0;

	BOOL FHasJoinGuard() const
	{
		return m_simpleInnerEquality.has_value() || m_requireInputStats || m_minInnerOuterRatio ||
			   m_statsOnlyIfHashable;
	}
	BOOL FHasSearchGuard() const { return m_externalCorrelatedApply.has_value() || FHasJoinGuard(); }

	SDSLRulePolicy();
};

// Parsed policy document. A rule identity of "*" is an optional library-wide
// default; canonical identities can override it without exposing the complete
// private rule bank in the policy document.
class CDSLPolicy : public CRefCount
{
private:
	std::vector<SDSLRulePolicy> m_entries;

public:
	void Append(const SDSLRulePolicy &entry) { m_entries.push_back(entry); }
	const std::vector<SDSLRulePolicy> &Entries() const { return m_entries; }
};

class CDSLPolicyLoader
{
public:
	// Strict YAML-subset parser. A null return means the whole document is
	// invalid; partial policy is never silently activated.
	static CDSLPolicy *PpolicyLoadBuffer(CMemoryPool *mp, const CHAR *szContent,
									  CWStringDynamic *pstrErrors);
	static CDSLPolicy *PpolicyLoadFile(CMemoryPool *mp, const CHAR *szPath,
									CWStringDynamic *pstrErrors);
	static BOOL FReadFile(const CHAR *path, std::string &text, CWStringDynamic *errors);
};

// Immutable scheduling metadata bound to one loaded rule library.
class CDSLPolicySnapshot
{
private:
	std::vector<SDSLRulePolicy> m_policies;
	std::unordered_map<const CDSLRule *, ULONG> m_rule_to_policy;
	std::vector<const CDSLRule *> m_rbo_rules[3];
	std::vector<const CDSLRule *> m_cbo_rules;
	BOOL m_fExplicitPolicy;
	BOOL m_cboSources[EdslopSentinel]{};

	void IndexSource(const CDSLOp *op);

	CDSLPolicySnapshot() : m_fExplicitPolicy(false) {}

public:
	CDSLPolicySnapshot(const CDSLPolicySnapshot &) = delete;
	CDSLPolicySnapshot(CDSLPolicySnapshot &&) = default;

	static CDSLPolicySnapshot *PsnapshotCompile(
		CMemoryPool *mp, const CDSLRuleArray *pdrgRules,
		const CDSLPolicy *ppolicy, CWStringDynamic *pstrErrors);

	const SDSLRulePolicy &Policy(const CDSLRule *prule) const;
	const SDSLRulePolicy *Ppolicy(const CDSLRule *prule) const;
	// Consumes rejected references from a private candidate list, never a rule bucket.
	void FilterCBOCandidates(CDSLRuleArray *candidates) const;
	BOOL FExplicitPolicy() const { return m_fExplicitPolicy; }
	ULONG UlRules() const { return (ULONG) m_policies.size(); }
	const std::vector<const CDSLRule *> &RboRules(EDslRulePhase phase) const;
	const std::vector<const CDSLRule *> &CboRules() const { return m_cbo_rules; }
	BOOL FHasCBOSourceOperator(EDslOpKind op) const
	{
		return static_cast<ULONG>(op) < EdslopSentinel && m_cboSources[op];
	}
};

const CHAR *SzDSLPlacement(EDslRulePlacement placement);
const CHAR *SzDSLPhase(EDslRulePhase phase);
const CHAR *SzDSLEffect(EDslRuleEffect effect);
const CHAR *SzDSLOrder(EDslRuleOrder order);

}  // namespace gpopt

#endif  // !GPOPT_CDSLPolicy_H
