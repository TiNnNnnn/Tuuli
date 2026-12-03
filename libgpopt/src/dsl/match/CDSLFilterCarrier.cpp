// Recover the Select representation and re-enter the rule's own matcher.
#include "CDSLFilterCarrier.h"

#include "../legacy/CDSLLegacyFilterMatcher.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarIdent.h"

using namespace gpopt;
using namespace gpopt::dslfilter;

const CDSLOp *
dslfilter::PopCollectChain(const CDSLOp *popFilterRoot,
								   const CDSLOp **rgpopFilters, ULONG ulCapacity,
								   ULONG *pulFilters)
{
	ULONG ulCount = 0;
	const CDSLOp *popCur = popFilterRoot;
	while (nullptr != popCur && EdslopFilter == popCur->Edslop())
	{
		if (ulCount == ulCapacity)
		{
			return nullptr;	 // chain longer than we handle
		}
		rgpopFilters[ulCount++] = popCur;

		// a Filter has exactly one relational child (child[0]); if the template
		// is malformed, stop.
		if (1 != popCur->UlChildren())
		{
			return nullptr;
		}
		popCur = (*popCur)[0];
	}
	*pulFilters = ulCount;
	return popCur;
}

BOOL
dslfilter::FDirectEquality(const CDSLRule *prule, EDslConstraintKind edslcon,
				const CDSLSymbol *psymFirst, const CDSLSymbol *psymSecond)
{
	if (psymFirst == psymSecond)
	{
		return true;
	}
	if (nullptr == prule || !prule->Pexprdefs()->FHasLegacyEqualities())
	{
		return false;
	}
	CDSLConstraintArray *pdrgpcon = prule->Pdrgpcon();
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		if (edslcon != pcon->Edslcon())
		{
			continue;
		}
		CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
		if (2 == pdrgpsym->Size() &&
			((psymFirst == (*pdrgpsym)[0] && psymSecond == (*pdrgpsym)[1]) ||
			 (psymFirst == (*pdrgpsym)[1] && psymSecond == (*pdrgpsym)[0])))
		{
			return true;
		}
	}
	return false;
}

void
dslfilter::ExtractJoinKeys(CMemoryPool *mp, CExpression *pexprJoin,
				CColRefArray *pdrgpcrLeft, CColRefArray *pdrgpcrRight)
{
	CColRefSet *pcrsLeft = (*pexprJoin)[0]->DeriveOutputColumns();
	CExpressionArray *pdrgpexprConj =
		CPredicateUtils::PdrgpexprConjuncts(mp, (*pexprJoin)[2]);
	for (ULONG ul = 0; ul < pdrgpexprConj->Size(); ul++)
	{
		CExpression *pexprConj = (*pdrgpexprConj)[ul];
		if (2 != pexprConj->Arity() ||
			!CPredicateUtils::FPlainEquality(pexprConj))
		{
			continue;
		}

		CColRef *pcrFirst = const_cast<CColRef *>(
			CScalarIdent::PopConvert((*pexprConj)[0]->Pop())->Pcr());
		CColRef *pcrSecond = const_cast<CColRef *>(
			CScalarIdent::PopConvert((*pexprConj)[1]->Pop())->Pcr());
		BOOL fFirstLeft = pcrsLeft->FMember(pcrFirst);
		BOOL fSecondLeft = pcrsLeft->FMember(pcrSecond);
		if (fFirstLeft && !fSecondLeft)
		{
			pdrgpcrLeft->Append(pcrFirst);
			pdrgpcrRight->Append(pcrSecond);
		}
		else if (fSecondLeft && !fFirstLeft)
		{
			pdrgpcrLeft->Append(pcrSecond);
			pdrgpcrRight->Append(pcrFirst);
		}
	}
	pdrgpexprConj->Release();
}

namespace
{
BOOL
FUsedColumnsEqual(CMemoryPool *mp, CExpression *pexpr,
				  CColRefArray *pdrgpcr)
{
	CColRefSet *pcrsUsed = pexpr->DeriveUsedColumns();
	CColRefSet *pcrsExpected = GPOS_NEW(mp) CColRefSet(mp);
	pcrsExpected->Include(pdrgpcr);
	BOOL fEqual = pcrsUsed->Size() == pcrsExpected->Size() &&
				  pcrsUsed->ContainsAll(pcrsExpected);
	pcrsExpected->Release();
	return fEqual;
}
}

BOOL
CDSLFilterCarrier::FMatchPushedDownInnerJoin(
	const CDSLOp *popFilterRoot, CExpression *pexprJoin,
	CDSLModel *pmodel) const
{
	if (nullptr == m_prule ||
		COperator::EopLogicalInnerJoin != pexprJoin->Pop()->Eopid() ||
		3 != pexprJoin->Arity())
	{
		return false;
	}

	const CDSLOp *rgpopFilters[MaxFilterChain];
	ULONG ulFilters = 0;
	const CDSLOp *popBase = PopCollectChain(
		popFilterRoot, rgpopFilters, MaxFilterChain, &ulFilters);
	if (nullptr == popBase || EdslopInnerJoin != popBase->Edslop() ||
		2 != popBase->UlChildren() || nullptr == popBase->Pdrgpsym() ||
		2 != popBase->Pdrgpsym()->Size())
	{
		return false;
	}

	CDSLMatchView::SJoinSpineRouteArray *pdrgproute =
		CDSLMatchView::PdrgprouteJoinSpine(
			m_mp, pexprJoin, COperator::EopLogicalSelect);
	BOOL fMatched = false;
	CColRefArray *pdrgpcrLeft = GPOS_NEW(m_mp) CColRefArray(m_mp);
	CColRefArray *pdrgpcrRight = GPOS_NEW(m_mp) CColRefArray(m_mp);
	ExtractJoinKeys(m_mp, pexprJoin, pdrgpcrLeft, pdrgpcrRight);
	for (ULONG ulRoute = 0; ulRoute < pdrgproute->Size() && !fMatched;
		 ulRoute++)
	{
		CDSLMatchView::SJoinSpineRoute *proute = (*pdrgproute)[ulRoute];
		CExpression *pexprPushedSelect = proute->m_pexprCarrier;
		if (2 != pexprPushedSelect->Arity() ||
			!(*pexprPushedSelect)[0]->DeriveOutputColumns()->ContainsAll(
				(*pexprPushedSelect)[1]->DeriveUsedColumns()))
		{
			continue;
		}

		// Cheap rule-guided prefilter: only a conjunct using the source-declared
		// root join-key side can have been pushed from Filter(InnerJoin). This
		// prevents deep join trees from invoking the full matcher for every Select.
		BOOL fEligible = false;
		CExpressionArray *pdrgpexprConj = CPredicateUtils::PdrgpexprConjuncts(
			m_mp, (*pexprPushedSelect)[1]);
		for (ULONG ulConj = 0; ulConj < pdrgpexprConj->Size() && !fEligible;
			 ulConj++)
		{
			CExpression *pexprConj = (*pdrgpexprConj)[ulConj];
			for (ULONG ulSide = 0; ulSide < 2 && !fEligible; ulSide++)
			{
				const CDSLSymbol *psymJoinAttrs =
					(*popBase->Pdrgpsym())[ulSide];
				CColRefArray *pdrgpcrSide =
					(0 == ulSide) ? pdrgpcrLeft : pdrgpcrRight;
				BOOL fLinked = true;
				for (ULONG ulFilter = 0; ulFilter < ulFilters; ulFilter++)
				{
					CDSLSymbolArray *pdrgpsymFilter =
						rgpopFilters[ulFilter]->Pdrgpsym();
					fLinked = fLinked && nullptr != pdrgpsymFilter &&
						2 == pdrgpsymFilter->Size() &&
						FDirectEquality(m_prule, EdslconAttrsEq,
									(*pdrgpsymFilter)[1], psymJoinAttrs);
				}
				fEligible = fLinked && 0 < pdrgpcrSide->Size() &&
					FUsedColumnsEqual(m_mp, pexprConj, pdrgpcrSide);
			}
		}
		pdrgpexprConj->Release();
		if (!fEligible)
		{
			continue;
		}

		proute->m_pexprRel->AddRef();
		(*pexprPushedSelect)[1]->AddRef();
		CExpression *pexprVirtualSelect = GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp),
			proute->m_pexprRel, (*pexprPushedSelect)[1]);

		// Probe in a disposable model. Rejected routes must not leave partial
		// symbol bindings in the caller's model.
		CDSLModel *pmodelProbe = GPOS_NEW(m_mp) CDSLModel(m_mp);
		fMatched = FMatch(popFilterRoot, pexprVirtualSelect, pmodelProbe);
		if (fMatched && nullptr != m_prule)
		{
			CDSLConstraintChecker checker(m_mp);
			fMatched = checker.FCheck(m_prule, pmodelProbe);
		}
		pmodelProbe->Release();
		if (fMatched)
		{
			fMatched = FMatch(popFilterRoot, pexprVirtualSelect, pmodel);
		}
		pexprVirtualSelect->Release();
	}
	pdrgpcrRight->Release();
	pdrgpcrLeft->Release();
	pdrgproute->Release();
	return fMatched;
}

BOOL
CDSLFilterCarrier::FMatchSubqueryCarrier(
	const CDSLOp *popFilterRoot, CExpression *pexprCarrier,
	CDSLModel *pmodel) const
{
	const COperator::EOperatorId eopid = pexprCarrier->Pop()->Eopid();
	if ((COperator::EopLogicalLeftSemiApplyIn != eopid &&
		 COperator::EopLogicalLeftSemiJoin != eopid) ||
		3 != pexprCarrier->Arity() ||
		CUtils::HasOuterRefs((*pexprCarrier)[1]))
	{
		return false;
	}

	const CDSLOp *rgpopFilters[MaxFilterChain];
	ULONG ulFilters = 0;
	const CDSLOp *popBase = PopCollectChain(
		popFilterRoot, rgpopFilters, MaxFilterChain, &ulFilters);
	if (1 != ulFilters || nullptr == popBase ||
		nullptr == rgpopFilters[0]->Pdrgpsym() ||
		2 != rgpopFilters[0]->Pdrgpsym()->Size())
	{
		return false;
	}

	CExpression *pexprPred = (*pexprCarrier)[2];
	CColRefSet *pcrsOuterUsed =
		GPOS_NEW(m_mp) CColRefSet(m_mp, *pexprPred->DeriveUsedColumns());
	pcrsOuterUsed->Exclude((*pexprCarrier)[1]->DeriveOutputColumns());
	CColRefArray *pdrgpcrOuter = pcrsOuterUsed->Pdrgpcr(m_mp);
	pcrsOuterUsed->Release();
	if (1 != pdrgpcrOuter->Size())
	{
		pdrgpcrOuter->Release();
		return false;
	}

	CDSLSymbolArray *pdrgpsym = rgpopFilters[0]->Pdrgpsym();
	const CDSLSymbol *psymPred = (*pdrgpsym)[0];
	BOOL fMatched = pmodel->FBind(psymPred, pexprPred) &&
		pmodel->FBind((*pdrgpsym)[1], pdrgpcrOuter) &&
		m_pmatcher->FMatch(popBase, (*pexprCarrier)[0], pmodel);
	pdrgpcrOuter->Release();
	if (!fMatched)
	{
		return false;
	}

	pexprCarrier->AddRef();
	return pmodel->FSetFilterCarrier(psymPred, pexprCarrier);
}

BOOL
CDSLFilterCarrier::FMatch(const CDSLOp *popFilterRoot,
						  CExpression *pexprSelect, CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != popFilterRoot);
	GPOS_ASSERT(EdslopFilter == popFilterRoot->Edslop());
	GPOS_ASSERT(nullptr != pexprSelect);

	// A Filter above an inner join may already have been pushed into one input.
	// Expose a temporary pre-pushdown view before applying the ordinary Select
	// matcher below.
	if (COperator::EopLogicalInnerJoin == pexprSelect->Pop()->Eopid())
	{
		// The explicit three-symbol Filter is the correlation-aware form.  A
		// correlated or subquery InnerJoin ON predicate has an exact Filter view.
		// Keeping it shared lets operator-local DSL rules compose without learning
		// ORCA's decorrelator recursion.
		CDSLSymbolArray *pdrgpsym = popFilterRoot->Pdrgpsym();
		if (3 == pexprSelect->Arity() &&
			((*pexprSelect)[2]->DeriveHasSubquery() ||
			 (nullptr != pdrgpsym && 3 == pdrgpsym->Size())))
		{
			CExpression *pexprView =
				CDSLMatchView::PexprCorrelatedInnerJoinFilter(m_mp, pexprSelect);
			if (nullptr != pexprView)
			{
				BOOL fMatched = FMatch(popFilterRoot, pexprView, pmodel);
				pexprView->Release();
				return fMatched;
			}
		}
		return FMatchPushedDownInnerJoin(popFilterRoot, pexprSelect, pmodel);
	}
	if (COperator::EopLogicalLeftSemiApplyIn == pexprSelect->Pop()->Eopid() ||
		COperator::EopLogicalLeftSemiJoin == pexprSelect->Pop()->Eopid())
	{
		return FMatchSubqueryCarrier(popFilterRoot, pexprSelect, pmodel);
	}

	// A subquery used below OR/NOT or another general boolean expression is
	// not a relational semi/anti filter.  The production subquery handler
	// preserves its three-valued value semantics as a Select over an
	// LeftOuterApply.  Expose that exact tree to an explicitly LeftApply-shaped
	// DSL template; ordinary Filter rules continue to see the
	// untranslated Select and therefore cannot acquire implicit lowering
	// behavior.
	if (COperator::EopLogicalSelect == pexprSelect->Pop()->Eopid() &&
		2 == pexprSelect->Arity() && (*pexprSelect)[1]->DeriveHasSubquery())
	{
		const CDSLOp *rgpopFilters[MaxFilterChain];
		ULONG ulFilters = 0;
		const CDSLOp *popBase = PopCollectChain(
			popFilterRoot, rgpopFilters, MaxFilterChain, &ulFilters);
		if (nullptr != popBase &&
			EdslopLeftOuterApply == popBase->Edslop())
		{
			CExpression *pexprLowered = CDSLMatchView::PexprLowerSubqueries(
				m_mp, pexprSelect, false /*fEnforceCorrelatedApply*/,
				false /*fScalarOnly*/);
			CExpression *pexprLoweredBase = pexprLowered;
			while (nullptr != pexprLoweredBase &&
				   COperator::EopLogicalSelect ==
					   pexprLoweredBase->Pop()->Eopid() &&
				   2 == pexprLoweredBase->Arity())
			{
				pexprLoweredBase = (*pexprLoweredBase)[0];
			}
			const COperator::EOperatorId eopidLoweredBase =
				nullptr == pexprLoweredBase
					? COperator::EopSentinel
					: pexprLoweredBase->Pop()->Eopid();
			const BOOL fDirectLeftApply =
				COperator::EopLogicalLeftOuterApply == eopidLoweredBase ||
				COperator::EopLogicalLeftOuterCorrelatedApply ==
					 eopidLoweredBase;
			if (nullptr != pexprLowered && !fDirectLeftApply)
			{
				// The regular value-context alternative may place a compensating
				// GbAgg above LeftApply.  When this rule explicitly names a direct
				// Apply, select the production handler's existing correlated
				// alternative before binding any model symbols.
				pexprLowered->Release();
				pexprLowered = CDSLMatchView::PexprLowerSubqueries(
					m_mp, pexprSelect, true /*fEnforceCorrelatedApply*/,
					false /*fScalarOnly*/);
			}
			if (nullptr != pexprLowered)
			{
				const BOOL fMatched = FMatch(popFilterRoot, pexprLowered, pmodel);
				pexprLowered->Release();
				return fMatched;
			}
		}
	}

	// Otherwise the live node must be a Select carrying (relational child,
	// predicate).
	if (COperator::EopLogicalSelect != pexprSelect->Pop()->Eopid() ||
		2 != pexprSelect->Arity())
	{
		return false;
	}
	// A representation view must pass the same typed scalar/scope checks as a
	// live Select. Return to the shared matcher instead of the legacy splitter.
	if (nullptr != m_prule && m_prule->FUsesTypedBindings())
	{
		return m_pmatcher->FMatch(popFilterRoot, pexprSelect, pmodel);
	}

	return CDSLLegacyFilterMatcher(m_mp, m_pmatcher, m_prule).FMatchSelectChain(popFilterRoot, pexprSelect, pmodel);
}
