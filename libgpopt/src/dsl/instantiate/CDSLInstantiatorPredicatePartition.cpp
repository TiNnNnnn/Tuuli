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
	const BOOL fAllCached =
		nullptr != m_phmDerivedPreds->Find(psymResidual) &&
		nullptr != m_phmDerivedPreds->Find(psymExternal) &&
		nullptr != m_phmDerivedCols->Find(psymResidualOuter) &&
		nullptr != m_phmDerivedCols->Find(psymResidualInner) &&
		nullptr != m_phmDerivedCols->Find(psymExternalLocal) &&
		nullptr != m_phmDerivedCols->Find(psymExternalOuter);
	if (fAllCached)
	{
		return true;
	}
	if (nullptr != m_phmDerivedPreds->Find(psymResidual) ||
		nullptr != m_phmDerivedPreds->Find(psymExternal) ||
		nullptr != m_phmDerivedCols->Find(psymResidualOuter) ||
		nullptr != m_phmDerivedCols->Find(psymResidualInner) ||
		nullptr != m_phmDerivedCols->Find(psymExternalLocal) ||
		nullptr != m_phmDerivedCols->Find(psymExternalOuter))
	{
		TracePredicateDomainSplitFailure("partial_cached_outputs");
		return false;
	}

	CExpression *pexprSource = PexprResolvePredicate(
		(*pdrgpsym)[0], pmodel, ulDepth + 1);
	const auto domain = [&](ULONG slot) {
		const auto *symbol = PsymResolve((*pdrgpsym)[slot]);
		CRefCount *binding = pmodel->PvalLookup(symbol);
		if (nullptr == binding && EdslsymTable != symbol->Esymkind())
			binding = PdrgpcrResolveCols(symbol, pmodel, ulDepth + 1);
		return CDSLColumnDomain::PcrsBinding(m_mp, binding);
	};
	CAutoRef<CColRefSet> outer(domain(7)), inner(domain(8));
	CColRefSet *pcrsOuter = outer.Value();
	CColRefSet *pcrsInner = inner.Value();
	if (nullptr == pexprSource || nullptr == pcrsOuter || nullptr == pcrsInner)
	{
		TracePredicateDomainSplitFailure("unbound_input");
		CRefCount::SafeRelease(pexprSource);
		return false;
	}

	if (!pcrsOuter->IsDisjoint(pcrsInner))
	{
		TracePredicateDomainSplitFailure("overlapping_table_domains");
		pexprSource->Release();
		return false;
	}
	CColRefSet *pcrsChildren = GPOS_NEW(m_mp) CColRefSet(m_mp, *pcrsOuter);
	pcrsChildren->Union(pcrsInner);
	CColRefSet *pcrsResidualOuter = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CColRefSet *pcrsResidualInner = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CColRefSet *pcrsExternalLocal = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CColRefSet *pcrsExternalOuter = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CExpressionArray *pdrgpexprResidual = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	CExpressionArray *pdrgpexprExternal = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	CExpressionArray *pdrgpexprConjuncts =
		CPredicateUtils::PdrgpexprConjuncts(m_mp, pexprSource);
	const ULONG ulConjuncts = pdrgpexprConjuncts->Size();
	BOOL fValid = true;
	for (ULONG ul = 0; fValid && ul < pdrgpexprConjuncts->Size(); ul++)
	{
		CExpression *pexprConjunct = (*pdrgpexprConjuncts)[ul];
		CColRefSet *pcrsUsed = GPOS_NEW(m_mp)
			CColRefSet(m_mp, *pexprConjunct->DeriveUsedColumns());
		// Anything wholly owned by the two current inputs remains a residual,
		// including a predicate local to only one side. Check this before the
		// external-domain case: a one-sided local predicate is necessarily
		// disjoint from the other side, but it is not a correlation.
		if (pcrsChildren->ContainsAll(pcrsUsed))
		{
			pexprConjunct->AddRef();
			pdrgpexprResidual->Append(pexprConjunct);
			CColRefSet *pcrsCurrent =
				GPOS_NEW(m_mp) CColRefSet(m_mp, *pcrsUsed);
			pcrsCurrent->Intersection(pcrsOuter);
			pcrsResidualOuter->Union(pcrsCurrent);
			pcrsCurrent->Release();
			pcrsCurrent = GPOS_NEW(m_mp) CColRefSet(m_mp, *pcrsUsed);
			pcrsCurrent->Intersection(pcrsInner);
			pcrsResidualInner->Union(pcrsCurrent);
			pcrsCurrent->Release();
		}
		else if (pcrsUsed->IsDisjoint(pcrsOuter) ||
				 pcrsUsed->IsDisjoint(pcrsInner))
		{
			pexprConjunct->AddRef();
			pdrgpexprExternal->Append(pexprConjunct);
			CColRefSet *pcrsLocal =
				GPOS_NEW(m_mp) CColRefSet(m_mp, *pcrsUsed);
			pcrsLocal->Intersection(pcrsChildren);
			pcrsExternalLocal->Union(pcrsLocal);
			pcrsLocal->Release();
			pcrsUsed->Difference(pcrsChildren);
			pcrsExternalOuter->Union(pcrsUsed);
		}
		else
		{
			fValid = false;
		}
		pcrsUsed->Release();
	}
	pdrgpexprConjuncts->Release();
	pexprSource->Release();
	fValid = fValid && 0 < pdrgpexprExternal->Size() &&
		0 < pcrsExternalOuter->Size();
	if (!fValid)
	{
		TracePredicateDomainSplitFailure(
			0 == pdrgpexprExternal->Size()
				? "missing_external_conjunct"
				: (0 == pcrsExternalOuter->Size()
					   ? "missing_external_reference"
					   : "mixed_domain_conjunct"),
			ulConjuncts, pdrgpexprResidual->Size(),
			pdrgpexprExternal->Size(), pcrsExternalOuter->Size());
		pdrgpexprResidual->Release();
		pdrgpexprExternal->Release();
		pcrsResidualOuter->Release();
		pcrsResidualInner->Release();
		pcrsExternalLocal->Release();
		pcrsExternalOuter->Release();
		pcrsChildren->Release();
		return false;
	}
	pcrsChildren->Release();

	CExpression *pexprResidual =
		CPredicateUtils::PexprConjunction(m_mp, pdrgpexprResidual);
	CExpression *pexprExternal =
		CPredicateUtils::PexprConjunction(m_mp, pdrgpexprExternal);
	CColRefArray *pdrgpcrResidualOuter = pcrsResidualOuter->Pdrgpcr(m_mp);
	CColRefArray *pdrgpcrResidualInner = pcrsResidualInner->Pdrgpcr(m_mp);
	CColRefArray *pdrgpcrExternalLocal = pcrsExternalLocal->Pdrgpcr(m_mp);
	CColRefArray *pdrgpcrExternalOuter = pcrsExternalOuter->Pdrgpcr(m_mp);
	pcrsResidualOuter->Release();
	pcrsResidualInner->Release();
	pcrsExternalLocal->Release();
	pcrsExternalOuter->Release();

	{
		BOOL fInserted GPOS_ASSERTS_ONLY = m_phmDerivedPreds->Insert(
			const_cast<CDSLSymbol *>(psymResidual), pexprResidual);
		GPOS_ASSERT(fInserted);
	}
	{
		BOOL fInserted GPOS_ASSERTS_ONLY = m_phmDerivedPreds->Insert(
			const_cast<CDSLSymbol *>(psymExternal), pexprExternal);
		GPOS_ASSERT(fInserted);
	}
	{
		BOOL fInserted GPOS_ASSERTS_ONLY = m_phmDerivedCols->Insert(
			const_cast<CDSLSymbol *>(psymResidualOuter),
			pdrgpcrResidualOuter);
		GPOS_ASSERT(fInserted);
	}
	{
		BOOL fInserted GPOS_ASSERTS_ONLY = m_phmDerivedCols->Insert(
			const_cast<CDSLSymbol *>(psymResidualInner),
			pdrgpcrResidualInner);
		GPOS_ASSERT(fInserted);
	}
	{
		BOOL fInserted GPOS_ASSERTS_ONLY = m_phmDerivedCols->Insert(
			const_cast<CDSLSymbol *>(psymExternalLocal), pdrgpcrExternalLocal);
		GPOS_ASSERT(fInserted);
	}
	{
		BOOL fInserted GPOS_ASSERTS_ONLY = m_phmDerivedCols->Insert(
			const_cast<CDSLSymbol *>(psymExternalOuter), pdrgpcrExternalOuter);
		GPOS_ASSERT(fInserted);
	}
	return true;
}
