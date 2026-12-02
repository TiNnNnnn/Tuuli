// Reconstruct a WeTune Filter chain and its unmatched predicates.
#include "gpopt/dsl/CDSLInstantiator.h"

#include "../instantiate/CDSLInstantiatorUtils.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CPredicateUtils.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{
const CDSLOp *
PopSourceFilterForPredicate(
	const CDSLOp *pop, const CDSLSymbol *psymPred)
{
	if (EdslopFilter == pop->Edslop() && nullptr != pop->Pdrgpsym() &&
		(2 == pop->Pdrgpsym()->Size() || 3 == pop->Pdrgpsym()->Size()) &&
		(*pop->Pdrgpsym())[0] == psymPred)
	{
		return pop;
	}
	for (ULONG ul = 0; ul < pop->UlChildren(); ul++)
	{
		const CDSLOp *popFound =
			PopSourceFilterForPredicate((*pop)[ul], psymPred);
		if (nullptr != popFound)
		{
			return popFound;
		}
	}
	return nullptr;
}
}  // namespace

CExpression *
CDSLInstantiator::PexprLegacyFilterPredicate(const CDSLSymbolArray *pdrgpsymTarget,
	const CDSLSymbol *psymSourcePred, CExpression *pexprBound, const CDSLModel *pmodel) const
{
	const CDSLOp *popSourceFilter = PopSourceFilterForPredicate(
		m_prule->PfragSrc()->PopRoot(), psymSourcePred);
	if (nullptr == popSourceFilter ||
		nullptr == popSourceFilter->Pdrgpsym() ||
		popSourceFilter->Pdrgpsym()->Size() != pdrgpsymTarget->Size())
	{
		// A target Filter may reuse a complete predicate bound by another source
		// operator (for example Apply). No remap is needed when its declared
		// dependency vector is already the predicate's exact column set.
		CColRefSet *pcrsDeclared = GPOS_NEW(m_mp) CColRefSet(m_mp);
		for (ULONG ulPart = 1; ulPart < pdrgpsymTarget->Size(); ulPart++)
		{
			CColRefArray *pdrgpcrPart = PdrgpcrResolveCols(
				PsymResolve((*pdrgpsymTarget)[ulPart]), pmodel);
			if (nullptr == pdrgpcrPart)
			{
				pcrsDeclared->Release();
				return nullptr;
			}
			pcrsDeclared->Include(pdrgpcrPart);
		}
		const BOOL fDependenciesExact =
			pcrsDeclared->Equals(pexprBound->DeriveUsedColumns());
		pcrsDeclared->Release();
		if (!fDependenciesExact)
		{
			return nullptr;
		}
		pexprBound->AddRef();
		return pexprBound;
	}

	UlongToColRefMap *phm = GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
	BOOL fRemap = false;
	BOOL fTypeChange = false;
	for (ULONG ulPart = 1; ulPart < pdrgpsymTarget->Size(); ulPart++)
	{
		const CDSLSymbol *psymSourceAttrs =
			(*popSourceFilter->Pdrgpsym())[ulPart];
		const CDSLSymbol *psymTargetAttrs =
			PsymResolve((*pdrgpsymTarget)[ulPart]);
		CColRefArray *pdrgpcrFrom =
			PdrgpcrResolveCols(psymSourceAttrs, pmodel);
		CColRefArray *pdrgpcrTo =
			PdrgpcrResolveCols(psymTargetAttrs, pmodel);
		if (nullptr == pdrgpcrFrom || nullptr == pdrgpcrTo ||
			pdrgpcrFrom->Size() != pdrgpcrTo->Size())
		{
			phm->Release();
			return nullptr;
		}
		for (ULONG ul = 0; ul < pdrgpcrFrom->Size(); ul++)
		{
			CColRef *pcrFrom = (*pdrgpcrFrom)[ul];
			CColRef *pcrTo = (*pdrgpcrTo)[ul];
			fTypeChange = fTypeChange ||
				!pcrFrom->RetrieveType()->MDId()->Equals(
					pcrTo->RetrieveType()->MDId());
			if (pcrFrom == pcrTo)
			{
				continue;
			}
			ULONG ulSourceId = pcrFrom->Id();
			CColRef *pcrExisting = phm->Find(&ulSourceId);
			if (nullptr != pcrExisting && pcrExisting != pcrTo)
			{
				phm->Release();
				return nullptr;
			}
			if (nullptr == pcrExisting)
			{
				BOOL fInserted GPOS_ASSERTS_ONLY = phm->Insert(
					GPOS_NEW(m_mp) ULONG(ulSourceId), pcrTo);
				GPOS_ASSERT(fInserted);
			}
			fRemap = true;
		}
	}

	if (!fRemap)
	{
		phm->Release();
		pexprBound->AddRef();
		return pexprBound;
	}
	CExpression *pexprRemapped = PexprRemapPredicate(m_mp, pexprBound, phm);
	phm->Release();
	if (fTypeChange)
	{
		CExpression *pexprTyped =
			PexprRebuildComparisons(m_mp, pexprRemapped);
		pexprRemapped->Release();
		return pexprTyped;
	}
	return pexprRemapped;
}

CExpression *
CDSLInstantiator::PexprBuildFilterCarrier(
	const CDSLOp *popFilter, const CDSLModel *pmodel,
	CExpression *pexprOuter) const
{
	CDSLSymbolArray *pdrgpsym = popFilter->Pdrgpsym();
	if (nullptr == pdrgpsym ||
		(2 != pdrgpsym->Size() && 4 != pdrgpsym->Size()))
	{
		return nullptr;
	}
	const CDSLSymbol *psymSourcePred = PsymResolve((*pdrgpsym)[0]);
	CExpression *pexprCarrier =
		pmodel->PexprFilterCarrier(psymSourcePred);
	CExpression *pexprPred = PexprBuildFilterPredicate(popFilter, pmodel);
	if (nullptr == pexprCarrier || nullptr == pexprPred ||
		3 != pexprCarrier->Arity())
	{
		CRefCount::SafeRelease(pexprPred);
		return nullptr;
	}

	CExpression *pexprInner = (*pexprCarrier)[1];
	pexprOuter->AddRef();
	pexprInner->AddRef();
	if (COperator::EopLogicalLeftSemiApplyIn ==
			pexprCarrier->Pop()->Eopid())
	{
		CLogicalApply *popApply =
			CLogicalApply::PopConvert(pexprCarrier->Pop());
		CColRefArray *pdrgpcrInner = popApply->PdrgPcrInner();
		if (nullptr == pdrgpcrInner || 1 != pdrgpcrInner->Size())
		{
			pexprOuter->Release();
			pexprInner->Release();
			pexprPred->Release();
			return nullptr;
		}
		return CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(
			m_mp, pexprOuter, pexprInner, (*pdrgpcrInner)[0],
			popApply->EopidOriginSubq(), pexprPred);
	}
	if (COperator::EopLogicalLeftSemiJoin == pexprCarrier->Pop()->Eopid())
	{
		CXform::EXformId exfidOrigin =
			CLogicalLeftSemiJoin::PopConvert(pexprCarrier->Pop())
				->OriginXform();
		return GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalLeftSemiJoin(m_mp, exfidOrigin),
			pexprOuter, pexprInner, pexprPred);
	}

	pexprOuter->Release();
	pexprInner->Release();
	pexprPred->Release();
	return nullptr;
}

CExpression *
CDSLInstantiator::PexprBuildLegacyFilter(const CDSLOp *pop, const CDSLModel *pmodel) const
{
	CExpressionArray *pdrgpexpr = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	const CDSLOp *popCurrent = pop;
	const CDSLOp *popCarrierFilter = nullptr;
	while (nullptr != popCurrent && EdslopFilter == popCurrent->Edslop())
	{
		CDSLSymbolArray *pdrgpsym = popCurrent->Pdrgpsym();
		if (nullptr == pdrgpsym ||
			(2 != pdrgpsym->Size() && 3 != pdrgpsym->Size()) ||
			1 != popCurrent->UlChildren())
		{
			pdrgpexpr->Release();
			return nullptr;
		}
		const CDSLSymbol *psymSourcePred =
			PsymResolve((*pdrgpsym)[0]);
		if (nullptr != pmodel->PexprFilterCarrier(psymSourcePred))
		{
			if (nullptr != popCarrierFilter)
			{
				pdrgpexpr->Release();
				return nullptr;
			}
			popCarrierFilter = popCurrent;
		}
		else
		{
			CExpression *pexprPredBound =
				PexprBuildFilterPredicate(popCurrent, pmodel);
			if (nullptr == pexprPredBound)
			{
				pdrgpexpr->Release();
				return nullptr;
			}
			pdrgpexpr->Append(pexprPredBound);
		}
		popCurrent = (*popCurrent)[0];
	}

	CExpression *pexprChild = PexprBuild(popCurrent, pmodel);
	if (nullptr == pexprChild)
	{
		pdrgpexpr->Release();
		return nullptr;
	}
	if (nullptr != popCarrierFilter)
	{
		CExpression *pexprWrapped = PexprBuildFilterCarrier(
			popCarrierFilter, pmodel, pexprChild);
		pexprChild->Release();
		pexprChild = pexprWrapped;
		if (nullptr == pexprChild)
		{
			pdrgpexpr->Release();
			return nullptr;
		}
	}
	CExpressionArray *pdrgpexprResidual = pmodel->PdrgpexprResidual();
	if (nullptr != pdrgpexprResidual)
	{
		const ULONG ulResidual = pdrgpexprResidual->Size();
		for (ULONG ul = 0; ul < ulResidual; ul++)
		{
			CExpression *pexprR = (*pdrgpexprResidual)[ul];
			pexprR->AddRef();
			pdrgpexpr->Append(pexprR);
		}
	}
	// Both remapped target predicates and untouched residuals must be evaluable
	// over the rebuilt child plus any explicitly declared correlated outer
	// dependencies. This is the construction-time half of target-side AttrsSub
	// checking; treating outer refs as child outputs would reject every valid
	// Filter<p local outer> target.
	CColRefSet *pcrsAvailable = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsAvailable->Include(pexprChild->DeriveOutputColumns());
	const CDSLOp *popAvailable = pop;
	while (nullptr != popAvailable &&
		   EdslopFilter == popAvailable->Edslop())
	{
		CDSLSymbolArray *pdrgpsym = popAvailable->Pdrgpsym();
		if (nullptr != pdrgpsym && 3 == pdrgpsym->Size())
		{
			CColRefArray *pdrgpcrOuter = PdrgpcrResolveCols(
				PsymResolve((*pdrgpsym)[2]), pmodel);
			if (nullptr == pdrgpcrOuter)
			{
				pcrsAvailable->Release();
				pexprChild->Release();
				pdrgpexpr->Release();
				return nullptr;
			}
			pcrsAvailable->Include(pdrgpcrOuter);
		}
		popAvailable = (*popAvailable)[0];
	}
	for (ULONG ul = 0; ul < pdrgpexpr->Size(); ul++)
	{
		if (!pcrsAvailable->ContainsAll(
				(*pdrgpexpr)[ul]->DeriveUsedColumns()))
		{
			pcrsAvailable->Release();
			pexprChild->Release();
			pdrgpexpr->Release();
			return nullptr;
		}
	}
	pcrsAvailable->Release();
	if (0 == pdrgpexpr->Size())
	{
		pdrgpexpr->Release();
		return pexprChild;
	}

	// Duplicate Filter predicates may already have been collapsed in the source
	// ORCA expression. Keep the target in that same canonical representation.
	CExpressionArray *pdrgpexprDedup =
		CUtils::PdrgpexprDedup(m_mp, pdrgpexpr);
	pdrgpexpr->Release();
	CExpression *pexprPred =
		CPredicateUtils::PexprConjunction(m_mp, pdrgpexprDedup);

	return GPOS_NEW(m_mp) CExpression(
		m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp), pexprChild, pexprPred);
}
