//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLModel.h
//
//	@doc:
//		The binding model produced by matching a rule's source template against
//		a real CExpression (WeTune's Model). Maps each DSL symbol (identity =
//		CDSLSymbol*) to the concrete ORCA artifact it was bound to:
//
//		  table  symbol -> CExpression*      (a relational subtree; Input<t>)
//		  attrs  symbol -> CColRefArray*     (ordered columns; join keys, refs)
//		  pred   symbol -> CExpression*      (a single conjunct predicate subtree)
//		  schema symbol -> CColRefArray*     (ordered output columns; Proj/Agg)
//		  func   symbol -> CExpressionArray* (aggregate expressions)
//		  scalar symbol -> CExpression*      (typed value; includes LIMIT scalars)
//		  expr   symbol -> CExpression*      (exact scalar expression list)
//
//		Design notes (see docs/WETUNE_ORCA_PER_OP_THREESTAGE.md):
//		  * Bind borrows its argument. Carrier setters consume a reference.
//		    Symbol keys always belong to the rule.
//		  * Equality-class checking (WeTune TableEq/AttrsEq/...) is done by the
//		    engine's Check phase by comparing the artifacts two symbols in the
//		    same class are bound to (pointer / colref identity).
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLModel_H
#define GPOPT_CDSLModel_H

#include "gpos/base.h"
#include "gpos/common/CHashMap.h"

#include "gpopt/base/CColRef.h"
#include "gpopt/base/COrderSpec.h"
#include "gpopt/base/CWindowFrame.h"
#include "gpopt/dsl/CDSLSymbolMap.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

class CDSLScalarContext;
class CDSLFrameBound : public CRefCount
{
private:
	CWindowFrame::EFrameBoundary m_efb;
	CExpression *m_pexprOffset;

public:
	CDSLFrameBound(CWindowFrame::EFrameBoundary efb, CExpression *pexprOffset);
	~CDSLFrameBound() override;
	BOOL Matches(CWindowFrame::EFrameBoundary edge, const CExpression *offset) const;
	BOOL Matches(const CDSLFrameBound *other) const
	{
		return other && Matches(other->m_efb, other->m_pexprOffset);
	}
};

//---------------------------------------------------------------------------
//	@class:
//		CDSLModel
//
//	@doc:
//		Symbol -> bound-artifact map for one (rule, expression) match attempt.
//		Keyed by CDSLSymbol identity (the builder interns symbols per rule, so a
//		pointer key is the same identity WeTune compares by reference).
//---------------------------------------------------------------------------
class CDSLModel : public CRefCount
{
private:
	CMemoryPool *m_mp;
	// Borrowed Memo occurrence; absent for standalone matching and RBO.
	CGroupExpression *m_pgexprSource;
	CExpression *m_pexprMatchedSource;
	friend class CDSLMatcher;
	void SetMatchedSource(CExpression *source);
	// Four entries cover a typical Filter or Project match. Larger bindings
	// continue in the pool-backed map without moving existing references.
	CDSLSymbolMap<CRefCount, 4> m_bindings;
	CDSLSymbolMap<CRefCount> m_scalar_contexts;
	// Symbols synthesized by constructive constraints during checking. Keeping
	// provenance makes repeated checks idempotent without treating arbitrary
	// target bindings as trusted matcher evidence.
	CDSLSymbolArray *m_pdrgpsymDerived;

	// A symbol can capture a value and several independent operator shells.
	// Each shell consumes a reference on set and lends it on lookup.
	struct SExpressions
	{
		EDslSymbolKind kind;
		CDSLSymbolMap<CExpression> entries;

		explicit SExpressions(EDslSymbolKind expected) : kind(expected) {}
		CExpression *Find(const CDSLSymbol *key) const;
		BOOL FSet(CMemoryPool *mp, const CDSLSymbol *key, CExpression *expr);
	};

	SExpressions m_in_sub_pred{EdslsymAttrs};
	SExpressions m_in_sub_carrier{EdslsymAttrs};
	SExpressions m_filter_carrier{EdslsymPred};
	SExpressions m_project_list_carrier{EdslsymExpr};
	SExpressions m_apply_carrier{EdslsymPred};
	SExpressions m_proj_list{EdslsymSchema};
	SExpressions m_virtual_identity_proj{EdslsymSchema};
	SExpressions m_proj_limit_shell{EdslsymSchema};
	SExpressions m_proj_agg_shell{EdslsymSchema};
	SExpressions m_agg_binding{EdslsymSchema};
	SExpressions m_window_carrier{EdslsymWindow};
	CDSLSymbolMap<CExpression> m_join_predicates;
	CDSLSymbolMap<CExpression> m_join_equalities;

	// Every matched Union/Union* expression, in source-tree traversal order.
	// The operator owns the ordered output-column array and one ordered input
	// array per branch; keeping the complete expression lets instantiation
	// preserve those mappings even when target constraints reorder branches.
	mutable CExpressionArray *m_pdrgpexprUnionBindings;
	// UnionAll tails created only by the n-ary-to-binary associative match view.
	// Marking them prevents target construction from flattening a genuine
	// nested UnionAll that happened to be bound to an ordinary Input symbol.
	using UnionTailSources = CHashMap<CExpression, CExpression, gpos::HashPtr<CExpression>,
		gpos::EqualPtr<CExpression>, CleanupRelease<CExpression>, CleanupRelease<CExpression>>;
	UnionTailSources *m_unionTailSources;

	// conjuncts of a matched Filter/Select that the rule did NOT consume — they
	// must be carried through to the instantiated target unchanged (dropping a
	// predicate = wrong plan). Populated by the filter matcher (#25), consumed by
	// the instantiator (#27). Owns one ref of each conjunct; NULL until a filter
	// match records residuals.
	CExpressionArray *m_pdrgpexprResidual;

	// Project-list scalar subtrees (CScalarProjectList), keyed by each Proj's
	// schema symbol. A rule may contain sibling or nested Proj nodes, so a single
	// global slot would let a later match overwrite an earlier one. Values are
	// opaque and AddRef'd; they preserve computed-column value subtrees that
	// attrs/schema bindings alone cannot represent.
	// set by the Agg matcher when the matched source root is a pure-dedup
	// CLogicalGbAgg (empty agg list) whose grouping columns form a key — i.e. a
	// redundant SELECT DISTINCT. The instantiator then drops the GbAgg by wrapping
	// the resolved relational child in Select(child, TRUE), mirroring ORCA's own
	// CXformSimplifyGbAgg::FDropGbAgg. No artifact to own — just a bit.
	BOOL m_fDedupDrop;

	// Original GbAgg when a Proj* source is matched against WeTune's virtual
	// dedup projection below a DISTINCT aggregate. The target removes that
	// virtual Proj*, so instantiation rebuilds this aggregate with DQA flags off.
	CExpression *m_pexprDistinctAgg;

public:
	CDSLModel(const CDSLModel &) = delete;

	explicit CDSLModel(CMemoryPool *mp, CGroupExpression *source = nullptr);

	~CDSLModel() override;

	// Ambient parameters come from the matched root, never target bindings.
	const CColRefSet *PcrsSourceOuter() const;
	BOOL FDeferredColumnsProvablySafe(const CColRefSet *used, BOOL deterministic) const;

	// the pool this model (and any transient work a matcher does for it) lives
	// in — the per-optimization xform pool, NOT the engine's long-lived pool.
	CMemoryPool *
	Pmp() const
	{
		return m_mp;
	}

	// bind a symbol to an artifact; AddRef's pval and takes ownership of that
	// ref. Returns false if the symbol was already bound to a DIFFERENT value
	// (WeTune's incompatible-reassignment failure); rebinding to the SAME value
	// is a no-op success. Column vectors compare ordered CColRef identities.
	BOOL FBind(const CDSLSymbol *psym, CRefCount *pval);

	// Bind a value produced by a constructive constraint and record its
	// provenance. The value ownership contract is identical to FBind().
	BOOL FBindDerived(const CDSLSymbol *psym, CRefCount *pval);
	BOOL FDerivedBinding(const CDSLSymbol *psym) const;
	CColRef *PcrCreateSubqueryResult(const void *constructor_slot,
		CExpression *subquery) const;

	// look up a bound artifact (NULL if unbound). Does NOT AddRef.
	CRefCount *PvalLookup(const CDSLSymbol *psym) const;
	CDSLScalarContext *PcontextScalar(const CDSLSymbol *symbol) const;
	BOOL FBindScalarContext(const CDSLSymbol *symbol, CDSLScalarContext *context);
	// Scalar-pattern alternatives only: copy bindings and occurrence witnesses,
	// NOT relation match views or checker-derived state. Conflicts change nothing.
	BOOL FCopyExpressionBindingsTo(CDSLModel *target) const;

	// typed convenience accessors; NULL if unbound. Do NOT AddRef.
	CExpression *PexprTable(const CDSLSymbol *psym) const;
	CExpression *PexprPred(const CDSLSymbol *psym) const;
	CExpression *PexprScalar(const CDSLSymbol *psym) const;
	CExpression *PexprExpr(const CDSLSymbol *psym) const;
	CColRefArray *PdrgpcrAttrs(const CDSLSymbol *psym) const;
	CColRefArray *PdrgpcrSchema(const CDSLSymbol *psym) const;
	CExpressionArray *PdrgpexprFunc(const CDSLSymbol *psym) const;
	COrderSpecArray *PdrgposOrder(const CDSLSymbol *psym) const;
	CExpression *PexprWindow(const CDSLSymbol *psym) const;
	CColRefArray *PdrgpcrRank(const CDSLSymbol *psym) const;
	CWindowFrameArray *PdrgpwfFrame(const CDSLSymbol *psym) const;

	ULONG Size() const { return m_bindings.Size(); }

	//------------------------------------------------------------------
	// residual conjuncts (filter split — #25 produces, #27 consumes)
	//------------------------------------------------------------------

	// record the conjuncts of a matched Filter/Select that the rule did not
	// consume. Takes ownership of pdrgpexpr (one ref); replaces any previous set.
	// Each element is expected to already carry the ref the array holds.
	void SetResidualConjuncts(CExpressionArray *pdrgpexpr);

	// the residual conjuncts recorded by the filter matcher; NULL if none were
	// recorded (i.e. no filter was split, or every conjunct was consumed). Does
	// NOT transfer ownership.
	CExpressionArray *
	PdrgpexprResidual() const
	{
		return m_pdrgpexprResidual;
	}

	// Record the exact comparison predicate for one source InSubFilter attrs
	// symbol. Takes ownership of pexpr. Returns false on an incompatible repeat.
	BOOL FSetInSubPred(const CDSLSymbol *psymAttrs, CExpression *pexpr)
	{
		return m_in_sub_pred.FSet(m_mp, psymAttrs, pexpr);
	}

	// Look up the predicate for a resolved source attrs symbol. No AddRef.
	CExpression *PexprInSubPred(const CDSLSymbol *psymAttrs) const
	{
		return m_in_sub_pred.Find(psymAttrs);
	}

	// Record the post-unnest Apply/SemiJoin representation used to match one
	// InSubFilter. Target construction preserves that phase representation.
	BOOL FSetInSubCarrier(const CDSLSymbol *psymAttrs, CExpression *pexpr)
	{
		return m_in_sub_carrier.FSet(m_mp, psymAttrs, pexpr);
	}
	CExpression *PexprInSubCarrier(const CDSLSymbol *psymAttrs) const
	{
		return m_in_sub_carrier.Find(psymAttrs);
	}

	// A WeTune SimpleFilter may be represented by a relational subquery-filter
	// carrier in ORCA. Record it by the Filter predicate symbol so target
	// construction can move the whole carrier instead of losing the subquery.
	BOOL FSetFilterCarrier(const CDSLSymbol *psymPred, CExpression *pexpr)
	{
		return m_filter_carrier.FSet(m_mp, psymPred, pexpr);
	}
	CExpression *PexprFilterCarrier(const CDSLSymbol *psymPred) const
	{
		return m_filter_carrier.Find(psymPred);
	}

	// Original Compute/explicit Proj scope; never infer outer references
	// from columns missing after a target rewrite. Setter consumes one ref.
	BOOL FSetProjectListCarrier(const CDSLSymbol *psymExpr, CExpression *pexpr)
	{
		return m_project_list_carrier.FSet(m_mp, psymExpr, pexpr);
	}
	CExpression *PexprProjectListCarrier(const CDSLSymbol *psymExpr) const
	{
		return m_project_list_carrier.Find(psymExpr);
	}

	// A scalar subquery in a Select predicate is exposed as the same InnerApply
	// view produced by ORCA's subquery handler. Keep that carrier by predicate
	// symbol so target construction can preserve required-inner-column and
	// origin-subquery metadata instead of manufacturing a pattern Apply.
	BOOL FSetApplyCarrier(const CDSLSymbol *psymPred, CExpression *pexpr)
	{
		return m_apply_carrier.FSet(m_mp, psymPred, pexpr);
	}
	CExpression *PexprApplyCarrier(const CDSLSymbol *psymPred) const
	{
		return m_apply_carrier.Find(psymPred);
	}

	//------------------------------------------------------------------
	// project list (Proj match — M1 produces, instantiator consumes)
	//------------------------------------------------------------------

	// Record the CScalarProjectList subtree for one matched Proj schema symbol.
	// Takes ownership of one ref of pexpr; duplicate keys are rejected.
	BOOL FSetProjList(const CDSLSymbol *psymSchema, CExpression *pexpr)
	{
		return m_proj_list.FSet(m_mp, psymSchema, pexpr);
	}

	// The project-list subtree for one Proj schema symbol; NULL if it was not
	// matched. Does NOT transfer ownership.
	CExpression *PexprProjList(const CDSLSymbol *psymSchema) const
	{
		return m_proj_list.Find(psymSchema);
	}

	// Original carrier of an implicit identity Project or a column-only DISTINCT.
	// The setter takes a reference and the getter borrows the stored expression.
	BOOL FSetVirtualIdentityProj(const CDSLSymbol *psymSchema,
								 CExpression *pexprCarrier)
	{
		return m_virtual_identity_proj.FSet(m_mp, psymSchema, pexprCarrier);
	}
	CExpression *PexprVirtualIdentityProj(const CDSLSymbol *psymSchema) const
	{
		return m_virtual_identity_proj.Find(psymSchema);
	}

	// ORCA can place an unmentioned Sort/Limit shell between Project and its
	// relational child. Record it by Project schema so target construction can
	// preserve the shell after rewriting the child.
	BOOL FSetProjLimitShell(const CDSLSymbol *psymSchema,
						 CExpression *pexpr)
	{
		return m_proj_limit_shell.FSet(m_mp, psymSchema, pexpr);
	}
	CExpression *PexprProjLimitShell(const CDSLSymbol *psymSchema) const
	{
		return m_proj_limit_shell.Find(psymSchema);
	}

	// Project(GbAgg(...)) can represent a DSL projection over the aggregate's
	// required input columns. Preserve the whole live shell around a rewritten
	// aggregate input.
	BOOL FSetProjAggShell(const CDSLSymbol *psymSchema, CExpression *pexpr)
	{
		return m_proj_agg_shell.FSet(m_mp, psymSchema, pexpr);
	}
	CExpression *PexprProjAggShell(const CDSLSymbol *psymSchema) const
	{
		return m_proj_agg_shell.Find(psymSchema);
	}

	// Preserve optimizer-only metadata when a target Agg keeps the same full
	// grouping set and relational child.  The source expression is keyed by its
	// schema symbol so SchemaEq aliases resolve to the correct matched Agg.
	BOOL FSetAggBinding(const CDSLSymbol *psymSchema, CExpression *pexpr)
	{
		return m_agg_binding.FSet(m_mp, psymSchema, pexpr);
	}
	CExpression *PexprAggBinding(const CDSLSymbol *psymSchema) const
	{
		return m_agg_binding.Find(psymSchema);
	}

	//------------------------------------------------------------------
	// set-op mappings (set-op match produces, instantiator consumes)
	//------------------------------------------------------------------

	// Add one matched logical set-op expression. AddRefs it.
	void AddUnionBinding(CExpression *pexprUnion);
	void AddNaryUnionTail(CExpression *tail, CExpression *source);
	CExpression *PexprNaryUnionSource(CExpression *tail) const;

	// Matched Union expressions; does not transfer ownership.
	CExpressionArray *
	PdrgpexprUnionBindings() const
	{
		if (nullptr == m_pdrgpexprUnionBindings)
		{
			m_pdrgpexprUnionBindings = GPOS_NEW(m_mp) CExpressionArray(m_mp);
		}
		return m_pdrgpexprUnionBindings;
	}

	//------------------------------------------------------------------
	// join predicate (Join match — M2 produces, instantiator consumes)
	//------------------------------------------------------------------

	// Record one source Join predicate under both of that node's attrs symbols.
	// This keeps nested Join predicates independent while allowing target-side
	// AttrsEq aliases (including swaps) to find the source predicate.
	// Keyed targets with explicit residuals use the separately captured
	// equality component; implicit residuals retain the complete ON.
	BOOL FSetJoinPred(const CDSLSymbol *psymLeftAttrs,
					  const CDSLSymbol *psymRightAttrs, CExpression *pexpr,
					  BOOL equalitiesOnly = false);

	// Return the predicate shared by a resolved attrs pair, or NULL if the pair
	// did not come from one matched source Join. Does not AddRef.
	CExpression *PexprJoinPred(const CDSLSymbol *psymLeftAttrs,
						   const CDSLSymbol *psymRightAttrs,
						   BOOL equalitiesOnly = false) const;

	// Preserve the exact ORCA SequenceProject shell by its window-items symbol.
	// Partition/order/frame symbols remain independently bound for constraints;
	// this carrier prevents target construction from approximating optimizer
	// metadata that the surface DSL intentionally treats as opaque values.
	BOOL FSetWindowCarrier(const CDSLSymbol *psymWindow, CExpression *pexpr)
	{
		return m_window_carrier.FSet(m_mp, psymWindow, pexpr);
	}
	CExpression *PexprWindowCarrier(const CDSLSymbol *psymWindow) const
	{
		return m_window_carrier.Find(psymWindow);
	}

	//------------------------------------------------------------------
	// dedup drop (Agg match — Agg matcher produces, instantiator consumes)
	//------------------------------------------------------------------

	// mark the matched source root as a redundant dedup GbAgg to be dropped
	// (grouping cols form a key, no agg functions). The instantiator wraps the
	// resolved child in Select(child, TRUE).
	void
	SetDedupDrop()
	{
		m_fDedupDrop = true;
	}

	// whether the Agg matcher flagged a redundant dedup GbAgg for elimination.
	BOOL
	FDedupDrop() const
	{
		return m_fDedupDrop;
	}

	BOOL FSetDistinctAgg(CExpression *pexprAgg);

	CExpression *
	PexprDistinctAgg() const
	{
		return m_pexprDistinctAgg;
	}
};
}  // namespace gpopt

#endif	// !GPOPT_CDSLModel_H
