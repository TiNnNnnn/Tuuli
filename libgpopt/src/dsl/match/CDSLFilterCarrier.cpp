// Recover the Select representation and re-enter the rule's own matcher.
#include "CDSLFilterCarrier.h"
#include "CDSLConjuncts.h"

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

	// Link the filter chain to join keys once, before walking the input tree.
	const auto linked = [&](ULONG side) {
		const CDSLSymbol *key = (*popBase->Pdrgpsym())[side];
		for (ULONG i = 0; i < ulFilters; ++i)
		{
			const auto *symbols = rgpopFilters[i]->Pdrgpsym();
			if (!symbols || 2 != symbols->Size() ||
				!FDirectEquality(m_prule, EdslconAttrsEq, (*symbols)[1], key))
				return false;
		}
		return true;
	};
	const BOOL left = linked(0), right = linked(1);
	if (!left && !right)
		return false;
	CAutoRef<CColRefArray> lhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CColRefArray> rhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
	ExtractJoinKeys(m_mp, pexprJoin, lhs.Value(), rhs.Value());
	if (0 == lhs->Size())
		return false;
	CAutoRef<CColRefSet> left_keys(
		left ? GPOS_NEW(m_mp) CColRefSet(m_mp, lhs.Value()) : nullptr);
	CAutoRef<CColRefSet> right_keys(
		right ? GPOS_NEW(m_mp) CColRefSet(m_mp, rhs.Value()) : nullptr);

	const auto eligible = [&](CExpression *select) {
		if (2 != select->Arity() || !(*select)[0]->DeriveOutputColumns()->ContainsAll(
				(*select)[1]->DeriveUsedColumns()))
			return false;
		return dslmatch::FAnyConjunct((*select)[1], [&](CExpression *conjunct) {
			const auto *used = conjunct->DeriveUsedColumns();
			return (left && used->Equals(left_keys.Value())) ||
				(right && used->Equals(right_keys.Value()));
		});
	};
	const auto match = [&](CExpression *select, CExpression *input) {
		input->AddRef();
		(*select)[1]->AddRef();
		CAutoRef<CExpression> view(GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp), input, (*select)[1]));
		// Rejected routes must not bind symbols in the caller's model.
		CAutoRef<CDSLModel> probe(GPOS_NEW(m_mp) CDSLModel(m_mp));
		return FMatch(popFilterRoot, view.Value(), probe.Value()) &&
			CDSLConstraintChecker(m_mp).FCheck(m_prule, probe.Value()) &&
			FMatch(popFilterRoot, view.Value(), pmodel);
	};
	return CDSLMatchView::FVisitJoinSpine(m_mp, pexprJoin,
		COperator::EopLogicalSelect, eligible, match);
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
