//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRuleEngine.h
//
//	@doc:
//		The shared, stateless-reentrant engine that owns the loaded rule library
//		and drives the three-stage rewrite (match -> check -> instantiate) for
//		the thin per-root-operator xform shells (CXformDSLRule_*).
//
//		Design (see docs/DSL_XFORM_ENGINE_DESIGN.md §五 and
//		docs/WETUNE_ORCA_PER_OP_THREESTAGE.md):
//		  * One process-global singleton with its OWN long-lived CMemoryPool that
//		    holds the parsed CDSLRule library — loaded once, reused across every
//		    optimization (rules carry no per-optimization CColRef, by construction
//		    of the template IR).
//		  * Rules are bucketed by their source-root ORCA EOperatorId; a shell for
//		    operator X looks up its own rule list and prefix trie.
//		  * Match/Check/Instantiate operate on the LIVE optimizer context passed
//		    in via the xform's CMemoryPool (COptCtxt::PoctxtFromTLS()).
//
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLRuleEngine_H
#define GPOPT_CDSLRuleEngine_H

#include <memory>
#include <string>

#include "gpos/base.h"
#include "gpos/common/CHashMap.h"

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRewriteDecision.h"
#include "gpopt/dsl/CDSLRuleLoader.h"
#include "gpopt/dsl/CDSLRulePrefixIndex.h"
#include "gpopt/operators/CExpression.h"
#include "gpopt/operators/COperator.h"

namespace gpopt
{
using namespace gpos;

struct SDSLRulePolicy;
class CDSLPolicySnapshot;

// Rule pointer -> physical one-based line in the source rule file. Keys are
// owned by m_pdrgprule; values are owned by this map. Rules not loaded from a
// file fall back to their stable admitted-library ordinal.
using CDSLRuleToIdMap =
	CHashMap<CDSLRule, ULONG, gpos::HashPtr<CDSLRule>,
			 gpos::EqualPtr<CDSLRule>, CleanupNULL<CDSLRule>,
			 CleanupDelete<ULONG> >;

//---------------------------------------------------------------------------
//	@class:
//		CDSLRuleEngine
//
//	@doc:
//		Process-global rule engine singleton. Thread-safe to READ after Init()
//		(the library is immutable once loaded).
//---------------------------------------------------------------------------
class CDSLRuleEngine
{
private:
	// global instance
	static CDSLRuleEngine *m_instance;

	// long-lived pool owning the loaded rule library + buckets
	CMemoryPool *m_mp;

	// the whole admitted library (owns one ref per rule)
	CDSLRuleArray *m_pdrgprule;
	CDSLPolicySnapshot *m_defaultPolicy;
	struct SCachedPolicy;
	std::shared_ptr<const SCachedPolicy> m_lastPolicy;

	// Dense operator ids, including EopSentinel for non-logical DSL roots.
	CDSLRulePrefixIndex *m_indexes[COperator::EopSentinel + 1]{};
	BOOL m_hasOrdinaryProj = false;

	// admitted rule pointer -> physical source line (or fallback ordinal)
	CDSLRuleToIdMap *m_phmRuleToId;

	// empty bucket returned for roots with no rules (avoids NULL checks in
	// shells); owned, allocated once.
	CDSLRuleArray *m_pdrgpruleEmpty;

	CDSLRuleEngine(CMemoryPool *mp, CDSLRuleArray *rules);
	void IndexRule(CDSLRule *rule, ULONG ordinal);
	const CDSLRulePrefixIndex *Pindex(COperator::EOperatorId root) const
	{
		return static_cast<ULONG>(root) <= COperator::EopSentinel ? m_indexes[root] : nullptr;
	}

public:
	CDSLRuleEngine(const CDSLRuleEngine &) = delete;

	~CDSLRuleEngine();

	//------------------------------------------------------------------
	// lifecycle
	//------------------------------------------------------------------

	// initialize the global instance and load the rule library from szPath
	// (one rule DSL per line, EQ-only). If szPath is NULL or the file is
	// missing, the engine initializes EMPTY (no rules) — shells then no-op.
	// Idempotent: a second call is ignored.
	static void Init(const CHAR *szPath, EDslSyntax syntax = EDslSyntax::Compat);

	// destroy the global instance (releases the library + its pool)
	static void Shutdown();

	// global accessor; NULL before Init()
	static CDSLRuleEngine *
	Instance()
	{
		return m_instance;
	}

	//------------------------------------------------------------------
	// dispatch
	//------------------------------------------------------------------

	// rules whose SOURCE root maps to eopid (never NULL; empty bucket if none)
	const CDSLRuleArray *PdrgpruleForRoot(COperator::EOperatorId eopid) const;

	// Whether the current query policy admits at least one CBO rule for this
	// root. Semantic-preparation producers use this before constructing a
	// logical contract that needs a DSL lowering to remain implementable.
	BOOL FHasEnabledCBORuleForRoot(COperator::EOperatorId eopid) const;

	// Caller owns the trie's candidate list. Equal CBO priorities keep file order.
	CDSLRuleArray *PdrgpruleCandidates(CMemoryPool *mp,
									 COperator::EOperatorId eopid,
									 CExpression *pexpr,
									 BOOL fFilterCBO = true) const;

	// Trie-driven memo bindings for a DSL shell. This is deliberately separate
	// from ORCA's generic CBinding path, so native xforms retain their exact
	// binding enumeration semantics. Caller owns the returned array.
	CExpressionArray *PdrgpexprBindings(CMemoryPool *mp,
									 COperator::EOperatorId eopid,
									 CGroupExpression *pgexprRoot) const;

	// total admitted rules (diagnostics)
	ULONG UlRules() const { return m_pdrgprule->Size(); }
	const CDSLPolicySnapshot *DefaultPolicy() const { return m_defaultPolicy; }
	std::shared_ptr<const CDSLPolicySnapshot> ResolvePolicy(
		CMemoryPool *mp, std::string text, CWStringDynamic *errors);
	const CDSLRuleArray *PdrgpruleAll() const { return m_pdrgprule; }

	// Stable physical source line. Returns zero only for a pointer that is not
	// owned by this engine.
	ULONG UlRuleId(const CDSLRule *prule) const;

	// Whether any loaded rule needs an ordinary (non-DISTINCT) Proj at the
	// source root. QueryContext uses this to preserve the otherwise implicit
	// top-level SQL projection as a memo-visible identity Project.
	BOOL FHasOrdinaryProjSourceRoot() const { return m_hasOrdinaryProj; }

	//------------------------------------------------------------------
	// three-stage rewrite
	//------------------------------------------------------------------

	// Evaluation owns the binding and target until a scheduler accepts it.
	CDSLRewriteDecision Evaluate(CMemoryPool *mp, const CDSLRule *rule,
								 CExpression *source, BOOL fingerprint = false) const;

	// Retained for callers that hold a decision beyond the current scope.
	CDSLRewriteDecision *PdecisionEvaluate(CMemoryPool *mp, const CDSLRule *rule,
										 CExpression *source, BOOL fingerprint = false) const
	{
		return GPOS_NEW(mp) CDSLRewriteDecision(Evaluate(mp, rule, source, fingerprint));
	}

	// Emit the scheduler-specific final state of one RBO decision. Evaluation
	// statuses and replacement outcomes share one machine-readable schema.
	void TraceRBOOutcome(CMemoryPool *mp, const CDSLRule *prule,
						 const SDSLRulePolicy *policy,
						 const CDSLRewriteDecision *pdecision,
						 CExpression *pexprSource,
						 CExpression *pexprTarget, const CHAR *szStatus,
						 const CHAR *szReason,
						 const CDSLRule *pruleSelected = nullptr,
						 CExpression *pexprState = nullptr,
						 const CHAR *szBindingPath = nullptr) const;

	// Run the complete match -> check -> instantiate pipeline for one rule.
	// When pg_orca.trace_dsl_rule is enabled, this is also the single attribution
	// point used by every operator shell. Caller owns the returned expression.
	CExpression *PexprApply(CMemoryPool *mp, const CDSLRule *prule,
							CExpression *pexpr) const;
};
}  // namespace gpopt

#endif	// !GPOPT_CDSLRuleEngine_H
