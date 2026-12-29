//---------------------------------------------------------------------------
// Generic matcher for quantified comparison filters (ANY / ALL).
//---------------------------------------------------------------------------
#include "CDSLQuantifiedMatcher.h"
#include "CDSLConjuncts.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "CDSLProjMatcher.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarSubqueryQuantified.h"

using namespace gpopt;

BOOL
CDSLQuantifiedMatcher::FMatch(const CDSLOp *pop, CExpression *pexpr,
							   CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != pop);
	GPOS_ASSERT(EdslopAny == pop->Edslop() || EdslopAll == pop->Edslop());
	if (2 != pop->UlChildren() || nullptr == pop->Pdrgpsym() ||
		2 != pop->Pdrgpsym()->Size())
	{
		return false;
	}

	const BOOL fAll = EdslopAll == pop->Edslop();
	const COperator::EOperatorId eopidSubquery =
		fAll ? COperator::EopScalarSubqueryAll
			 : COperator::EopScalarSubqueryAny;

	// Pre-unnest representation: Select(outer, outer_expr OP ANY/ALL(inner)).
	if (COperator::EopLogicalSelect == pexpr->Pop()->Eopid() &&
		2 == pexpr->Arity())
	{
		CAutoRef<CExpressionArray> rest(
			CPredicateUtils::PdrgpexprConjuncts(m_mp, (*pexpr)[1]));
		// Moving siblings below a quantifier changes evaluation demand.
		if (1 < rest->Size() && !dslproperties::FQueryDemandInsensitive((*pexpr)[1]))
			return false;
		CAutoRef<CExpression> quantified(dslmatch::PexprTakeFirst(rest.Value(),
			[&](CExpression *term) { return eopidSubquery == term->Pop()->Eopid(); }));
		if (!quantified.Value() || 2 != quantified->Arity()) return false;

		auto *op = CScalarSubqueryQuantified::PopConvert(quantified->Pop());
		if (!CDSLMatchView::FQuantifiedScope((*quantified)[0], op->Pcr(), (*quantified)[1]))
			return false;
		CAutoRef<CColRefArray> inner(GPOS_NEW(m_mp) CColRefArray(m_mp));
		inner->Append(const_cast<CColRef *>(op->Pcr()));
		CAutoRef<CColRefArray> attrs((*quantified)[1]->DeriveUsedColumns()->Pdrgpcr(m_mp));
		CAutoRef<CExpression> cmp(CDSLMatchView::PexprQuantifiedComparison(m_mp, quantified.Value()));
		CAutoRef<CExpression> outer(
			dslmatch::PexprResidualInput(m_mp, (*pexpr)[0], rest.Reset()));
		const auto &symbols = *pop->Pdrgpsym();
		if (quantified.Value() == (*pexpr)[1] && m_pmatcher->Prule() &&
			m_pmatcher->Prule()->FUsesTypedBindings())
		{
			pexpr->AddRef();
			if (!pmodel->FSetFilterCarrier(symbols[0], pexpr)) return false;
		}
		return dslproperties::FQueryDemandInsensitive(cmp.Value()) &&
			m_pmatcher->FMatchPredicate(symbols[0], cmp.Value(), pmodel) &&
			pmodel->FBind(symbols[1], attrs.Value()) &&
			m_pmatcher->FMatch((*pop)[0], outer.Value(), pmodel) &&
			CDSLProjMatcher(m_mp, m_pmatcher).FMatchMembershipInput(
				pop, (*quantified)[0], inner.Value(), pmodel);
	}

	// Correlated ALL retains the quantified comparison. A regular NotIn Apply
	// instead stores the inverse comparison identifying rows that violate ALL.
	// Bind the same logical DSL predicate from both carrier representations.
	const COperator::EOperatorId eopidApply =
		fAll ? COperator::EopLogicalLeftAntiSemiApplyNotIn
			 : COperator::EopLogicalLeftSemiApplyIn;
	const COperator::EOperatorId eopidCorrelatedApply =
		fAll ? COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn
			 : COperator::EopLogicalLeftSemiCorrelatedApplyIn;
	if ((eopidApply != pexpr->Pop()->Eopid() &&
		 eopidCorrelatedApply != pexpr->Pop()->Eopid()) ||
		3 != pexpr->Arity() ||
		COperator::EopScalarCmp != (*pexpr)[2]->Pop()->Eopid())
	{
		return false;
	}
	CLogicalApply *popApply = CLogicalApply::PopConvert(pexpr->Pop());
	CColRefArray *pdrgpcrInner = popApply->PdrgPcrInner();
	if (eopidSubquery != popApply->EopidOriginSubq() ||
		nullptr == pdrgpcrInner || 1 != pdrgpcrInner->Size() ||
		2 != (*pexpr)[2]->Arity())
	{
		return false;
	}
	CExpression *comparison = (*pexpr)[2];
	if (!dslproperties::FQueryDemandInsensitive(comparison)) return false;
	CAutoRef<CExpression> commuted;
	if (CUtils::FScalarIdent((*comparison)[0], (*pdrgpcrInner)[0]))
	{
		CScalarCmp *op = CScalarCmp::PopConvert(comparison->Pop())->PopCommutedOp(m_mp);
		if (nullptr == op) return false;
		(*comparison)[0]->AddRef();
		(*comparison)[1]->AddRef();
		commuted = GPOS_NEW(m_mp) CExpression(m_mp, op, (*comparison)[1], (*comparison)[0]);
		comparison = commuted.Value();
	}
	if (!CUtils::FScalarIdent((*comparison)[1], (*pdrgpcrInner)[0]) ||
		!CDSLMatchView::FQuantifiedScope((*pexpr)[1], (*pdrgpcrInner)[0], (*comparison)[0]))
		return false;

	const BOOL fCorrelatedCarrier =
		eopidCorrelatedApply == pexpr->Pop()->Eopid();
	CExpression *pexprCmp =
		fAll && !fCorrelatedCarrier
			? CDSLMatchView::PexprInverseComparison(m_mp, comparison)
			: comparison;
	if (!fAll || fCorrelatedCarrier)
	{
		pexprCmp->AddRef();
	}
	if (nullptr == pexprCmp)
	{
		return false;
	}
	CColRefSet *pcrsOuterUsed =
		GPOS_NEW(m_mp) CColRefSet(m_mp, *pexprCmp->DeriveUsedColumns());
	pcrsOuterUsed->Exclude((*pexpr)[1]->DeriveOutputColumns());
	CColRefArray *pdrgpcrOuter = pcrsOuterUsed->Pdrgpcr(m_mp);
	pcrsOuterUsed->Release();
	BOOL fMatched = (pexprCmp == (*pexpr)[2] ||
			dslproperties::FQueryDemandInsensitive(pexprCmp)) &&
		m_pmatcher->FMatchPredicate((*pop->Pdrgpsym())[0], pexprCmp, pmodel) &&
		pmodel->FBind((*pop->Pdrgpsym())[1], pdrgpcrOuter) &&
		m_pmatcher->FMatch((*pop)[0], (*pexpr)[0], pmodel) &&
		CDSLProjMatcher(m_mp, m_pmatcher).FMatchMembershipInput(
			pop, (*pexpr)[1], pdrgpcrInner, pmodel);
	if (fMatched)
	{
		pexpr->AddRef();
		fMatched = pmodel->FSetInSubCarrier((*pop->Pdrgpsym())[1], pexpr);
	}
	pexprCmp->Release();
	pdrgpcrOuter->Release();
	return fMatched;
}

// EOF
