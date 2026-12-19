// Bind the residual and correlated predicates together with their column domains.
#include "gpopt/dsl/CDSLInstantiator.h"

#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpos/common/CAutoRef.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

namespace
{
void
TracePredicateDomainSplitFailure(const CHAR *szReason, ULONG ulConjuncts = 0,
								 ULONG ulResidual = 0,
								 ULONG ulExternal = 0,
								 ULONG ulExternalOuter = 0)
{
	if (GPOS_FTRACE(EopttracePrintDSLRule))
	{
		GPOS_TRACE_FORMAT(
			"DSL_CONSTRAINT_TRACE kind=PredicateDomainSplit stage=instantiate "
			"status=rejected reason=%s conjuncts=%d residual=%d external=%d "
			"external_outer=%d",
			szReason, ulConjuncts, ulResidual, ulExternal, ulExternalOuter);
	}
}
}  // namespace

BOOL
CDSLInstantiator::FMaterializePredicateDomainSplit(
	const CDSLConstraint *pcon, const CDSLModel *pmodel, ULONG ulDepth) const
{
	if (nullptr == pcon || 9 != pcon->Pdrgpsym()->Size() ||
		nullptr == m_prule || ulDepth > UlBindingDepthLimit())
	{
		TracePredicateDomainSplitFailure("invalid_arguments");
		return false;
	}
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	const CDSLSymbol *psymResidual = PsymResolve((*pdrgpsym)[1]);
	const CDSLSymbol *psymExternal = PsymResolve((*pdrgpsym)[2]);
	const CDSLSymbol *psymResidualOuter = PsymResolve((*pdrgpsym)[3]);
	const CDSLSymbol *psymResidualInner = PsymResolve((*pdrgpsym)[4]);
	const CDSLSymbol *psymExternalLocal = PsymResolve((*pdrgpsym)[5]);
	const CDSLSymbol *psymExternalOuter = PsymResolve((*pdrgpsym)[6]);
	ULONG cached = 0;
	for (const auto *key : {psymResidual, psymExternal})
		if (m_derived_expressions.Find(key)) ++cached;
	for (const auto *key : {psymResidualOuter, psymResidualInner, psymExternalLocal, psymExternalOuter})
		if (m_derived_columns.Find(key)) ++cached;
	if (cached == 6) return true;
	if (cached != 0)
	{
		TracePredicateDomainSplitFailure("partial_cached_outputs");
		return false;
	}

	CAutoRef<CExpression> source(PexprResolvePredicate((*pdrgpsym)[0], pmodel, ulDepth + 1));
	const auto domain = [&](ULONG slot) {
		const auto *symbol = PsymResolve((*pdrgpsym)[slot]);
		CRefCount *binding = pmodel->PvalLookup(symbol);
		if (nullptr == binding && EdslsymTable != symbol->Esymkind())
			binding = PdrgpcrResolveCols(symbol, pmodel, ulDepth + 1);
		return CDSLColumnDomain::PcrsBinding(m_mp, binding);
	};
	CAutoRef<CColRefSet> outer(domain(7)), inner(domain(8));
	if (!source.Value() || !outer.Value() || !inner.Value())
	{
		TracePredicateDomainSplitFailure("unbound_input");
		return false;
	}
	if (!outer->IsDisjoint(inner.Value()))
	{
		TracePredicateDomainSplitFailure("overlapping_table_domains");
		return false;
	}

	CAutoRef<CColRefSet> children(GPOS_NEW(m_mp) CColRefSet(m_mp, *outer));
	children->Union(inner.Value());
	CAutoRef<CColRefSet> residualUsed(GPOS_NEW(m_mp) CColRefSet(m_mp));
	CAutoRef<CColRefSet> externalUsed(GPOS_NEW(m_mp) CColRefSet(m_mp));
	CAutoRef<CExpressionArray> residual(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	CAutoRef<CExpressionArray> external(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	CAutoRef<CExpressionArray> conjuncts(CPredicateUtils::PdrgpexprConjuncts(m_mp, source.Value()));
	BOOL valid = true;
	for (ULONG i = 0; i < conjuncts->Size(); ++i)
	{
		CExpression *atom = (*conjuncts)[i];
		const CColRefSet *used = atom->DeriveUsedColumns();
		// A predicate over just one local input is still a residual.
		if (children->ContainsAll(used))
		{
			atom->AddRef();
			residual->Append(atom);
			residualUsed->Union(used);
		}
		else if (used->IsDisjoint(outer.Value()) || used->IsDisjoint(inner.Value()))
		{
			atom->AddRef();
			external->Append(atom);
			externalUsed->Union(used);
		}
		else
		{
			valid = false;
			break;
		}
	}

	// Intersection and difference distribute over union. Split each accumulated
	// set once, without mutating the borrowed input domains or per-atom properties.
	CAutoRef<CColRefSet> externalOuter(GPOS_NEW(m_mp) CColRefSet(m_mp, *externalUsed));
	externalOuter->Difference(children.Value());
	if (!valid || !external->Size() || !externalOuter->Size())
	{
		TracePredicateDomainSplitFailure(
			!external->Size() ? "missing_external_conjunct"
				: (!externalOuter->Size() ? "missing_external_reference" : "mixed_domain_conjunct"),
			conjuncts->Size(), residual->Size(), external->Size(), externalOuter->Size());
		return false;
	}
	CAutoRef<CColRefSet> residualInner(GPOS_NEW(m_mp) CColRefSet(m_mp, *residualUsed));
	residualUsed->Intersection(outer.Value());
	residualInner->Intersection(inner.Value());
	externalUsed->Intersection(children.Value());

	return m_derived_expressions.Insert(m_mp, psymResidual,
				CPredicateUtils::PexprConjunction(m_mp, residual.Reset())) &&
		m_derived_expressions.Insert(m_mp, psymExternal,
				CPredicateUtils::PexprConjunction(m_mp, external.Reset())) &&
		PdrgpcrCacheColumns(psymResidualOuter, residualUsed->Pdrgpcr(m_mp)) &&
		PdrgpcrCacheColumns(psymResidualInner, residualInner->Pdrgpcr(m_mp)) &&
		PdrgpcrCacheColumns(psymExternalLocal, externalUsed->Pdrgpcr(m_mp)) &&
		PdrgpcrCacheColumns(psymExternalOuter, externalOuter->Pdrgpcr(m_mp));
}
