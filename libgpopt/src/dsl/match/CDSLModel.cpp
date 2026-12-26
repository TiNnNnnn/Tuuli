//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLModel.cpp
//
//	@doc:
//		Implementation of the symbol-binding model (see CDSLModel.h).
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/search/CGroupExpression.h"
#include "gpopt/search/CGroupProxy.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/xforms/CXformUtils.h"
#include "naucrates/md/IMDTypeBool.h"

using namespace gpopt;

CDSLFrameBound::CDSLFrameBound(CWindowFrame::EFrameBoundary efb,
							   CExpression *pexprOffset)
	: m_efb(efb), m_pexprOffset(pexprOffset)
{
	if (nullptr != m_pexprOffset)
	{
		m_pexprOffset->AddRef();
	}
}

CDSLFrameBound::~CDSLFrameBound()
{
	CRefCount::SafeRelease(m_pexprOffset);
}

BOOL
CDSLFrameBound::Matches(CWindowFrame::EFrameBoundary edge, const CExpression *offset) const
{
	return m_efb == edge && (m_pexprOffset == offset ||
		(m_pexprOffset && offset && CDSLMatchView::FSameCapturedExpression(m_pexprOffset, offset)));
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLModel::CDSLModel
//---------------------------------------------------------------------------
CDSLModel::CDSLModel(CMemoryPool *mp, CGroupExpression *source)
	: m_mp(mp),
	  m_pgexprSource(source),
	  m_pexprMatchedSource(nullptr),
	  m_pdrgpexprResidual(nullptr),
	  m_fDedupDrop(false),
	  m_pexprDistinctAgg(nullptr)
{
	GPOS_ASSERT(nullptr != mp);
	m_pdrgpsymDerived = nullptr;
	m_pdrgpexprUnionBindings = nullptr;
	m_unionTailSources = nullptr;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLModel::~CDSLModel
//---------------------------------------------------------------------------
CDSLModel::~CDSLModel()
{
	CRefCount::SafeRelease(m_pexprMatchedSource);
	CRefCount::SafeRelease(m_pdrgpsymDerived);
	CRefCount::SafeRelease(m_pdrgpexprUnionBindings);
	CRefCount::SafeRelease(m_unionTailSources);
	CRefCount::SafeRelease(m_pdrgpexprResidual);
	CRefCount::SafeRelease(m_pexprDistinctAgg);
}

void
CDSLModel::SetMatchedSource(CExpression *source)
{
	source->AddRef();
	CRefCount::SafeRelease(m_pexprMatchedSource);
	m_pexprMatchedSource = source;
}

const CColRefSet *
CDSLModel::PcrsSourceOuter() const
{
	return nullptr == m_pexprMatchedSource || !m_pexprMatchedSource->Pop()->FLogical()
		? nullptr : m_pexprMatchedSource->DeriveOuterReferences();
}

CExpression *
CDSLModel::SExpressions::Find(const CDSLSymbol *key) const
{
	GPOS_ASSERT(key && key->Esymkind() == kind);
	return entries.Find(key);
}

BOOL
CDSLModel::SExpressions::FSet(CMemoryPool *mp, const CDSLSymbol *key, CExpression *expr)
{
	GPOS_ASSERT(expr);
	CExpression *existing = Find(key);
	if (!existing) return entries.Insert(mp, key, expr);

	// A window carrier identifies the exact source occurrence.
	const BOOL compatible = kind == EdslsymWindow
		? existing == expr : CDSLMatchView::FSameCapturedExpression(existing, expr);
	expr->Release();
	return compatible;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLModel::SetResidualConjuncts
//
//	@doc:
//		Take ownership of the unconsumed-conjunct list (filter split, #25). A
//		second call replaces the previous set (the earlier one is released).
//---------------------------------------------------------------------------
void
CDSLModel::SetResidualConjuncts(CExpressionArray *pdrgpexpr)
{
	CRefCount::SafeRelease(m_pdrgpexprResidual);
	m_pdrgpexprResidual = pdrgpexpr;
}

void
CDSLModel::AddUnionBinding(CExpression *pexprUnion)
{
	GPOS_ASSERT(nullptr != pexprUnion);
	const COperator::EOperatorId eopid = pexprUnion->Pop()->Eopid();
	GPOS_ASSERT(COperator::EopLogicalUnion == eopid ||
				COperator::EopLogicalUnionAll == eopid ||
				COperator::EopLogicalIntersect == eopid ||
				COperator::EopLogicalIntersectAll == eopid ||
				COperator::EopLogicalDifference == eopid ||
				COperator::EopLogicalDifferenceAll == eopid);
	if (!m_pdrgpexprUnionBindings)
		m_pdrgpexprUnionBindings = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	pexprUnion->AddRef();
	m_pdrgpexprUnionBindings->Append(pexprUnion);
}

void
CDSLModel::AddNaryUnionTail(CExpression *tail, CExpression *source)
{
	GPOS_ASSERT(COperator::EopLogicalUnionAll == tail->Pop()->Eopid());
	GPOS_ASSERT(tail->Arity() + 1 == source->Arity());
	if (nullptr == m_unionTailSources)
		m_unionTailSources = GPOS_NEW(m_mp) UnionTailSources(m_mp);
	tail->AddRef();
	source->AddRef();
	BOOL inserted GPOS_ASSERTS_ONLY = m_unionTailSources->Insert(tail, source);
	GPOS_ASSERT(inserted);
}

CExpression *
CDSLModel::PexprNaryUnionSource(CExpression *tail) const
{
	return nullptr == m_unionTailSources ? nullptr : m_unionTailSources->Find(tail);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLModel::FSetJoinPred
//
//	@doc:
//		Index one source Join predicate by both attrs symbols. Existing bindings are
//		accepted only when they carry the same scalar tree.
//---------------------------------------------------------------------------
BOOL
CDSLModel::FSetJoinPred(const CDSLSymbol *psymLeftAttrs,
						 const CDSLSymbol *psymRightAttrs,
						 CExpression *pexpr, BOOL equalitiesOnly)
{
	GPOS_ASSERT(nullptr != psymLeftAttrs);
	GPOS_ASSERT(nullptr != psymRightAttrs);
	GPOS_ASSERT(nullptr != pexpr);

	auto &predicates = equalitiesOnly ? m_join_equalities : m_join_predicates;
	// Check both sides before publishing either one.
	auto *left = predicates.Find(psymLeftAttrs);
	auto *right = predicates.Find(psymRightAttrs);
	if ((left && !CDSLMatchView::FSameCapturedExpression(left, pexpr)) ||
		(right && !CDSLMatchView::FSameCapturedExpression(right, pexpr)))
		return false;
	if (!left)
	{
		pexpr->AddRef();
		if (!predicates.Insert(m_mp, psymLeftAttrs, pexpr)) return false;
	}
	if (!right && psymLeftAttrs != psymRightAttrs)
	{
		pexpr->AddRef();
		return predicates.Insert(m_mp, psymRightAttrs, pexpr);
	}
	return true;
}

CExpression *
CDSLModel::PexprJoinPred(const CDSLSymbol *psymLeftAttrs,
						 const CDSLSymbol *psymRightAttrs, BOOL equalitiesOnly) const
{
	const auto &predicates = equalitiesOnly ? m_join_equalities : m_join_predicates;
	auto *left = predicates.Find(psymLeftAttrs);
	auto *right = predicates.Find(psymRightAttrs);
	return left && right && CDSLMatchView::FSameCapturedExpression(left, right) ? left : nullptr;
}

BOOL
CDSLModel::FSetDistinctAgg(CExpression *pexprAgg)
{
	GPOS_ASSERT(nullptr != pexprAgg);
	if (nullptr != m_pexprDistinctAgg)
	{
		return m_pexprDistinctAgg == pexprAgg;
	}
	pexprAgg->AddRef();
	m_pexprDistinctAgg = pexprAgg;
	return true;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLModel::FBind
//
//	@doc:
//		Bind a symbol to an artifact. Rebinding to the same value is a no-op
//		success; rebinding to a different value fails (WeTune incompatible
//		reassignment). AddRef's the value on first insert.
//---------------------------------------------------------------------------
BOOL
CDSLModel::FBind(const CDSLSymbol *psym, CRefCount *pval)
{
	GPOS_ASSERT(nullptr != psym);
	GPOS_ASSERT(nullptr != pval);

	CRefCount *pvalExisting = PvalLookup(psym);
	if (nullptr != pvalExisting)
	{
		// Matchers can allocate fresh vectors for each occurrence of a shared symbol.
		const auto kind = psym->Esymkind();
		if (kind == EdslsymOrder)
			return COrderSpec::Equals(static_cast<COrderSpecArray *>(pvalExisting),
									  static_cast<COrderSpecArray *>(pval));
		if (kind == EdslsymFrame)
			return CDSLMatchView::FSameWindowFrames(static_cast<CWindowFrameArray *>(pvalExisting),
												   static_cast<CWindowFrameArray *>(pval));
		if (kind == EdslsymAttrs || kind == EdslsymSchema || kind == EdslsymRank)
			return static_cast<CColRefArray *>(pvalExisting)->Equals(
				static_cast<CColRefArray *>(pval));
		if (kind == EdslsymFrameBound)
		{
			return static_cast<CDSLFrameBound *>(pvalExisting)->Matches(
				static_cast<CDSLFrameBound *>(pval));
		}
		// already bound: only compatible if it is the SAME artifact
		return pvalExisting == pval;
	}

	if (EdslsymPred == psym->Esymkind() &&
		!CDSLMatchView::FBooleanValue(dynamic_cast<CExpression *>(pval)))
		return false;

	pval->AddRef();
	return m_bindings.Insert(m_mp, psym, pval);
}

CDSLScalarContext *
CDSLModel::PcontextScalar(const CDSLSymbol *symbol) const
{
	return static_cast<CDSLScalarContext *>(m_scalar_contexts.Find(symbol));
}

BOOL
CDSLModel::FBindScalarContext(const CDSLSymbol *symbol, CDSLScalarContext *context)
{
	const auto *existing = PcontextScalar(symbol);
	if (nullptr != existing) return existing->Matches(context);
	context->AddRef();
	return m_scalar_contexts.Insert(m_mp, symbol, context);
}

BOOL
CDSLModel::FDeferredColumnsProvablySafe(const CColRefSet *used, BOOL deterministic) const
{
	if (!dslproperties::FDeferredColumnsProvablySafe(m_pexprMatchedSource, used, deterministic))
		return false;
	// Match views may introduce carriers absent from the original source tree.
	return m_apply_carrier.entries.FAll([&](const CDSLSymbol *, CExpression *carrier) {
		return dslproperties::FDeferredColumnsProvablySafe(carrier, used, deterministic);
	});
}

BOOL
CDSLModel::FCopyExpressionBindingsTo(CDSLModel *target) const
{
	// Validate both maps before copying any bindings from a speculative match.
	for (BOOL copy : {false, true})
	{
		const auto transfer = [&](const auto &from, auto &to) {
			if (!copy && to.Size() == 0) return true;
			return from.FAll([&](const CDSLSymbol *key, CRefCount *value) {
				if (auto *existing = to.Find(key)) return existing == value;
				if (!copy) return true;
				value->AddRef();
				return to.Insert(target->m_mp, key, value);
			});
		};
		if (!transfer(m_bindings, target->m_bindings) ||
			!transfer(m_scalar_contexts, target->m_scalar_contexts))
			return false;
	}
	return true;
}

BOOL
CDSLModel::FBindDerived(const CDSLSymbol *psym, CRefCount *pval)
{
	if (!FBind(psym, pval))
	{
		return false;
	}
	if (FDerivedBinding(psym))
	{
		return true;
	}
	if (nullptr == m_pdrgpsymDerived)
	{
		m_pdrgpsymDerived = GPOS_NEW(m_mp) CDSLSymbolArray(m_mp);
	}
	const_cast<CDSLSymbol *>(psym)->AddRef();
	m_pdrgpsymDerived->Append(const_cast<CDSLSymbol *>(psym));
	return true;
}

BOOL
CDSLModel::FDerivedBinding(const CDSLSymbol *psym) const
{
	if (nullptr == m_pdrgpsymDerived) return false;
	for (ULONG ul = 0; ul < m_pdrgpsymDerived->Size(); ul++)
	{
		if ((*m_pdrgpsymDerived)[ul] == psym)
		{
			return true;
		}
	}
	return false;
}

CColRef *
CDSLModel::PcrCreateRank(const CDSLOp *source, const CDSLSymbol *rank) const
{
	// Direct set inputs have fixed positional maps across bindings. Name a fresh
	// rank by its source template and symbol, independently of target Input copies.
	auto create = [&]() { return CXformUtils::PcrCreateRowNumber(m_mp); };
	if (!m_pgexprSource || !m_pexprMatchedSource ||
		m_pexprMatchedSource->Pop() != m_pgexprSource->Pop() ||
		!CUtils::FLogicalSetOp(m_pgexprSource->Pop()) ||
		source->Eopid() != m_pgexprSource->Pop()->Eopid() ||
		source->UlChildren() != 2 || m_pexprMatchedSource->Arity() != 2 ||
		(*source)[0]->Edslop() != EdslopInput || (*source)[1]->Edslop() != EdslopInput)
		return create();

	return COptCtxt::PoctxtFromTLS()->PcrDSLColumn(m_pgexprSource, source, rank->Id(), create);
}

CColRef *
CDSLModel::PcrCreateSubqueryResult(const void *constructor_slot,
	CExpression *subquery) const
{
	// Equivalent alternatives in one source group share scalar output identity.
	// Standalone/RBO trees, synthetic views and distinct constructor slots stay
	// fresh. Output binding/provenance is still validated on every invocation.
	if (nullptr != m_pgexprSource && nullptr != m_pgexprSource->Pgroup() &&
		nullptr != subquery->Pgexpr())
	{
		// Use the group's existing first expression as the identity owner; no
		// new Memo state or changes to group equivalence are needed.
		CGroupProxy group(m_pgexprSource->Pgroup());
		return group.PgexprFirst()->PcrDSLSubqueryMarker(constructor_slot, subquery->Pgexpr());
	}
	COptCtxt *context = COptCtxt::PoctxtFromTLS();
	return context->Pcf()->PcrCreate(
		context->Pmda()->PtMDType<gpmd::IMDTypeBool>(), default_type_modifier);
}


//---------------------------------------------------------------------------
//	@function:
//		CDSLModel::PvalLookup
//---------------------------------------------------------------------------
CRefCount *
CDSLModel::PvalLookup(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(nullptr != psym);
	return m_bindings.Find(psym);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLModel typed accessors
//
//	@doc:
//		Typed views over the stored CRefCount*. The stored dynamic type is
//		guaranteed by the binder (Match) matching the symbol kind; here we just
//		static_cast. NULL when unbound.
//---------------------------------------------------------------------------
CExpression *
CDSLModel::PexprTable(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymTable == psym->Esymkind());
	return dynamic_cast<CExpression *>(PvalLookup(psym));
}

CExpression *
CDSLModel::PexprPred(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymPred == psym->Esymkind());
	return dynamic_cast<CExpression *>(PvalLookup(psym));
}

CExpression *
CDSLModel::PexprScalar(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymScalar == psym->Esymkind());
	return dynamic_cast<CExpression *>(PvalLookup(psym));
}

CExpression *
CDSLModel::PexprExpr(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymExpr == psym->Esymkind());
	return dynamic_cast<CExpression *>(PvalLookup(psym));
}

CColRefArray *
CDSLModel::PdrgpcrAttrs(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymAttrs == psym->Esymkind());
	// CColRefArray is CDynamicPtrArray<CColRef, CleanupNULL>, itself a
	// CRefCount; recover via static_cast (dynamic_cast on template arrays is
	// unreliable).
	return static_cast<CColRefArray *>(PvalLookup(psym));
}

CColRefArray *
CDSLModel::PdrgpcrSchema(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymSchema == psym->Esymkind());
	return static_cast<CColRefArray *>(PvalLookup(psym));
}

CExpressionArray *
CDSLModel::PdrgpexprFunc(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymFunc == psym->Esymkind());
	return static_cast<CExpressionArray *>(PvalLookup(psym));
}

COrderSpecArray *
CDSLModel::PdrgposOrder(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymOrder == psym->Esymkind());
	return static_cast<COrderSpecArray *>(PvalLookup(psym));
}

CExpression *
CDSLModel::PexprWindow(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymWindow == psym->Esymkind());
	return dynamic_cast<CExpression *>(PvalLookup(psym));
}

CColRefArray *
CDSLModel::PdrgpcrRank(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymRank == psym->Esymkind());
	return static_cast<CColRefArray *>(PvalLookup(psym));
}

CWindowFrameArray *
CDSLModel::PdrgpwfFrame(const CDSLSymbol *psym) const
{
	GPOS_ASSERT(EdslsymFrame == psym->Esymkind());
	return static_cast<CWindowFrameArray *>(PvalLookup(psym));
}

// EOF
