//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLLegacyInstantiation.cpp
// Compatibility helpers for legacy column bindings and IN predicates.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLInstantiator.h"

#include "gpopt/dsl/CDSLExprListUtils.h"

using namespace gpopt;

CColRefArray *
CDSLInstantiator::PdrgpcrFromLegacyEquality(const CDSLSymbol *psym,
	const CDSLModel *pmodel, ULONG ulDepth, BOOL *implicit) const
{
	BOOL hasEquality = false;
	CDSLConstraintArray *pdrgpcon = m_prule->Pdrgpcon();
	// An equality may name another target-side value that is itself derived
	// (for example, a Union input row equal to its derived output row).
	// Source aliases are handled by BuildAliasMap; follow only the remaining
	// target equality here, with the existing depth bound preventing cycles.
	const EDslConstraintKind edslconEq =
		EdslsymAttrs == psym->Esymkind() ? EdslconAttrsEq
										  : EdslconSchemaEq;
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		if (edslconEq != pcon->Edslcon() ||
			2 != pcon->Pdrgpsym()->Size())
		{
			continue;
		}
		for (ULONG side = 0; side < 2; side++)
		{
			if ((*pcon->Pdrgpsym())[side] == psym)
			{
				hasEquality = true;
				CColRefArray *pdrgpcrPeer = PdrgpcrResolveCols(
					(*pcon->Pdrgpsym())[1 - side], pmodel, ulDepth + 1);
				if (nullptr != pdrgpcrPeer)
				{
					return pdrgpcrPeer;
				}
			}
		}
	}
	// Only an undeclared target slot may inherit metadata from its operator.
	if (nullptr != implicit) *implicit = !hasEquality && EdslsideTarget == psym->Eside();
	return nullptr;
}

CExpression *
CDSLInstantiator::PexprResolveLegacyExpr(const CDSLSymbol *psym, const CDSLModel *pmodel, ULONG ulDepth) const
{
	const CDSLConstraint *pconDef = nullptr;
	ULONG ulDefOutput = 0;
	CDSLConstraintArray *pdrgpcon = m_prule->Pdrgpcon();
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		ULONG ulOutput = gpos::ulong_max;
		if (EdslconExprConcat == pcon->Edslcon() &&
			3 == pcon->Pdrgpsym()->Size() &&
			(*pcon->Pdrgpsym())[0] == psym)
		{
			ulOutput = 0;
		}
		else if (EdslconExprNulls == pcon->Edslcon() &&
				 3 == pcon->Pdrgpsym()->Size() &&
				 (*pcon->Pdrgpsym())[0] == psym)
		{
			ulOutput = 0;
		}
		else if (EdslconExprSplit == pcon->Edslcon() &&
				 4 == pcon->Pdrgpsym()->Size())
		{
			if ((*pcon->Pdrgpsym())[0] == psym)
			{
				ulOutput = 0;
			}
			else if ((*pcon->Pdrgpsym())[1] == psym)
			{
				ulOutput = 1;
			}
		}
		if (gpos::ulong_max == ulOutput)
		{
			continue;
		}
		if (nullptr != pconDef)
		{
			return nullptr;  // ambiguous derived definition
		}
		pconDef = pcon;
		ulDefOutput = ulOutput;
	}
	if (nullptr == pconDef)
	{
		return nullptr;
	}
	if (EdslconExprNulls == pconDef->Edslcon())
	{
		const auto *symbols = pconDef->Pdrgpsym();
		return PexprBuildNulls(psym, PdrgpcrResolveCols((*symbols)[1], pmodel, ulDepth + 1),
							   (*symbols)[2]);
	}

	if (EdslconExprSplit == pconDef->Edslcon())
	{
		CExpression *pexprUpper = PexprResolveExpr(
			(*pconDef->Pdrgpsym())[2], pmodel, ulDepth + 1);
		CExpression *pexprLower = PexprResolveExpr(
			(*pconDef->Pdrgpsym())[3], pmodel, ulDepth + 1);
		CExpression *pexprMerged = nullptr;
		CExpression *pexprResidual = nullptr;
		const BOOL fSplit = CDSLExprListUtils::FSplit(
			m_mp, pexprUpper, pexprLower, &pexprMerged, &pexprResidual);
		CRefCount::SafeRelease(pexprUpper);
		CRefCount::SafeRelease(pexprLower);
		if (!fSplit)
		{
			return nullptr;
		}
		CExpression *pexprResult =
			0 == ulDefOutput ? pexprMerged : pexprResidual;
		(0 == ulDefOutput ? pexprResidual : pexprMerged)->Release();
		return pexprResult;
	}

	CExpression *pexprLeft = PexprResolveExpr(
		(*pconDef->Pdrgpsym())[1], pmodel, ulDepth + 1);
	CExpression *pexprRight = PexprResolveExpr(
		(*pconDef->Pdrgpsym())[2], pmodel, ulDepth + 1);
	CExpression *pexprResult = CDSLExprListUtils::PexprConcat(
		m_mp, pexprLeft, pexprRight);
	CRefCount::SafeRelease(pexprLeft);
	CRefCount::SafeRelease(pexprRight);
	return pexprResult;
}

BOOL
CDSLInstantiator::FBindLegacyAliases(const CDSLRule *prule)
{
	CDSLConstraintArray *pdrgpcon = prule->Pdrgpcon();
	const ULONG ulCon = pdrgpcon->Size();
	BOOL fChanged = false;
	for (ULONG ul = 0; ul < ulCon; ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		if (EdslsymSentinel == CDSLConstraintKindTable::EsymkindEquality(pcon->Edslcon()))
		{
			continue;
		}

		CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
		if (2 != pdrgpsym->Size())
		{
			continue;
		}
		for (ULONG side = 0; side < 2; side++)
		{
			CDSLSymbol *psymTgt = (*pdrgpsym)[side];
			CDSLSymbol *psymPeer = (*pdrgpsym)[1 - side];
			if (EdslsideTarget != psymTgt->Eside() ||
				nullptr != m_phmAlias->Find(psymTgt))
			{
				continue;
			}
			CDSLSymbol *psymSrc = EdslsideSource == psymPeer->Eside()
				? psymPeer
				: m_phmAlias->Find(psymPeer);
			if (nullptr != psymSrc && EdslsideSource == psymSrc->Eside())
			{
				BOOL fOk = m_phmAlias->Insert(psymTgt, psymSrc);
				GPOS_ASSERT(fOk);
				(void) fOk;
				fChanged = true;
			}
		}
	}
	return fChanged;
}
