//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLInSubMatcher.cpp
//--------------------------------------------------------------------------
#include "CDSLInSubMatcher.h"
#include "CDSLConjuncts.h"
#include "CDSLJoinPredicate.h"
#include "gpos/common/CAutoRef.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "CDSLProjMatcher.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/operators/CScalarSubqueryExists.h"

#include <utility>

using namespace gpopt;

namespace
{
BOOL
FStoreMembership(CDSLModel *model, const CDSLSymbol *attrs, CExpression *carrier)
{
	(*carrier)[2]->AddRef();
	if (!model->FSetInSubPred(attrs, (*carrier)[2]))
		return false;
	carrier->AddRef();
	return model->FSetInSubCarrier(attrs, carrier);
}

BOOL
FPredicateRejectsNull(CMemoryPool *mp, CExpressionArray *pdrgpexpr,
					  CColRef *pcr)
{
	CColRefSet *pcrs = GPOS_NEW(mp) CColRefSet(mp);
	pcrs->Include(pcr);
	BOOL fRejects = false;
	for (ULONG ul = 0; ul < pdrgpexpr->Size() && !fRejects; ul++)
	{
		CExpression *pexprPred = (*pdrgpexpr)[ul];
		fRejects = pexprPred->DeriveUsedColumns()->FMember(pcr) &&
				   CPredicateUtils::FNullRejecting(mp, pexprPred, pcrs);
	}
	pcrs->Release();
	return fRejects;
}

// Build Select(rel, conjunction) and consume the conjunct array. A synthesized
// IS NOT NULL predicate is added only when the existing predicates do not
// already reject NULL for pcrRequiredNotNull.
CExpression *
PexprSelectWithNotNull(CMemoryPool *mp, CExpression *pexprRel,
					   CExpressionArray *pdrgpexprConj,
					   CColRef *pcrRequiredNotNull)
{
	if (!dslproperties::FExpressionProvesNotNull(mp, pexprRel, pcrRequiredNotNull) &&
		!FPredicateRejectsNull(mp, pdrgpexprConj, pcrRequiredNotNull))
	{
		pdrgpexprConj->Append(CUtils::PexprIsNotNull(
			mp, CUtils::PexprScalarIdent(mp, pcrRequiredNotNull)));
	}
	if (0 == pdrgpexprConj->Size())
	{
		pdrgpexprConj->Release();
		pexprRel->AddRef();
		return pexprRel;
	}
	pexprRel->AddRef();
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprRel,
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj));
}
}  // namespace

BOOL
CDSLInSubMatcher::FBindOuterAttrs(const CDSLOp *pop,
								 CExpression *pexprScalar,
								 CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
	if (nullptr == pdrgpsym || 1 != pdrgpsym->Size())
	{
		return false;
	}

	CColRefArray *pdrgpcr = pexprScalar->DeriveUsedColumns()->Pdrgpcr(m_mp);
	BOOL fBound = 0 < pdrgpcr->Size() &&
				  pmodel->FBind((*pdrgpsym)[0], pdrgpcr);
	pdrgpcr->Release();
	return fBound;
}

BOOL
CDSLInSubMatcher::FMatchInner(const CDSLOp *pop,
							 CExpression *pexprInner,
							 const CColRef *pcrProjected,
							 CDSLModel *pmodel) const
{
	CColRefArray *pdrgpcrProjected = GPOS_NEW(m_mp) CColRefArray(m_mp);
	if (nullptr != pcrProjected)
	{
		pdrgpcrProjected->Append(const_cast<CColRef *>(pcrProjected));
	}
	const BOOL fMatched = CDSLProjMatcher(m_mp, m_pmatcher).FMatchMembershipInput(
		pop, pexprInner, pdrgpcrProjected, pmodel);
	pdrgpcrProjected->Release();
	return fMatched;
}

BOOL
CDSLInSubMatcher::FMatchCorrelatedExists(const CDSLOp *pop,
							  CExpression *pexpr,
							  CDSLModel *pmodel) const
{
	const BOOL typed = nullptr != m_pmatcher->Prule() &&
		m_pmatcher->Prule()->FUsesTypedBindings();
	// Decorrelation changes evaluation demand. Audit the complete predicate,
	// including ignored SELECT items and any residual conjuncts, before peeling.
	if (typed && !dslproperties::FQueryDemandInsensitive((*pexpr)[1]))
		return false;
	CAutoRef<CExpressionArray> outerRest(
		CPredicateUtils::PdrgpexprConjuncts(m_mp, (*pexpr)[1]));
	CAutoRef<CExpression> exists(
		dslmatch::PexprTakeFirst(outerRest.Value(), CDSLMatchView::FDirectExists));
	if (!exists.Value()) return false;
	for (ULONG i = 0; i < outerRest->Size(); ++i)
		if (CDSLMatchView::FDirectExists((*outerRest)[i])) return false;

	// EXISTS can retain the translator's SELECT list above the correlation.
	CExpression *select = (*exists)[0];
	while (COperator::EopLogicalProject == select->Pop()->Eopid() && 2 == select->Arity())
		select = (*select)[0];
	if (COperator::EopLogicalSelect != select->Pop()->Eopid() || 2 != select->Arity())
		return false;

	CExpression *outer = (*pexpr)[0], *inner = (*select)[0];
	const auto *lhs = outer->DeriveOutputColumns();
	const auto *rhs = inner->DeriveOutputColumns();
	CColRef *leftKey = nullptr, *rightKey = nullptr;
	const auto correlation = [&](CExpression *term) {
		if (2 != term->Arity() || !CPredicateUtils::FPlainEquality(term))
			return false;
		CColRef *a = const_cast<CColRef *>(CScalarIdent::PopConvert((*term)[0]->Pop())->Pcr());
		CColRef *b = const_cast<CColRef *>(CScalarIdent::PopConvert((*term)[1]->Pop())->Pcr());
		if (!lhs->FMember(a) || !rhs->FMember(b))
		{
			if (!lhs->FMember(b) || !rhs->FMember(a)) return false;
			std::swap(a, b);
		}
		leftKey = a;
		rightKey = b;
		return true;
	};
	CAutoRef<CExpressionArray> innerRest(
		CPredicateUtils::PdrgpexprConjuncts(m_mp, (*select)[1]));
	CAutoRef<CExpression> comparison(dslmatch::PexprTakeFirst(innerRest.Value(), correlation));
	if (!comparison.Value()) return false;
	for (ULONG i = 0; i < innerRest->Size(); ++i)
		if (correlation((*innerRest)[i])) return false;

	// Keep SQL null rejection on both inputs even if the target drops membership.
	CAutoRef<CExpression> left(PexprSelectWithNotNull(m_mp, outer, outerRest.Reset(), leftKey));
	CAutoRef<CExpression> right(PexprSelectWithNotNull(m_mp, inner, innerRest.Reset(), rightKey));
	if (typed)
	{
		// Reuse the comparison, output and correlation checks for a semi join.
		CAutoRef<CExpression> view(GPOS_NEW(m_mp) CExpression(m_mp,
			GPOS_NEW(m_mp) CLogicalLeftSemiJoin(m_mp),
			left.Reset(), right.Reset(), comparison.Reset()));
		return FMatch(pop, view.Value(), pmodel);
	}

	CAutoRef<CColRefArray> keys(GPOS_NEW(m_mp) CColRefArray(m_mp));
	keys->Append(leftKey);
	const auto *attrs = (*pop->Pdrgpsym())[0];
	return pmodel->FBind(attrs, keys.Value()) &&
		m_pmatcher->FMatch((*pop)[0], left.Value(), pmodel) &&
		FMatchInner(pop, right.Value(), rightKey, pmodel) &&
		pmodel->FSetInSubPred(attrs, comparison.Reset());
}

BOOL
CDSLInSubMatcher::FMatchSemiJoin(const CDSLOp *pop, CExpression *pexpr,
								 CDSLModel *pmodel) const
{
	if (3 != pexpr->Arity()) return false;
	// InSubFilter denotes an uncorrelated relational membership test. A live
	// SemiJoin with outer references has LATERAL/correlation dependencies that
	// this DSL operator does not bind, so treating it as the same view would let
	// a target move those dependencies across a dedup or join boundary.
	if (0 != pexpr->DeriveOuterReferences()->Size())
	{
		return false;
	}

	const auto &symbols = *pop->Pdrgpsym();
	const BOOL extended = 5 == symbols.Size();
	const BOOL typed = m_pmatcher->Prule() && m_pmatcher->Prule()->FUsesTypedBindings();
	// Scalar membership observes the complete RHS. The five-slot keyed join
	// instead binds the residual and checks the full predicate's row scope.
	if (typed && (extended ? !CDSLExprListUtils::FRowScalar((*pexpr)[2])
		: (!dslproperties::FQueryDemandInsensitive((*pexpr)[1]) ||
		   !dslproperties::FQueryDemandInsensitive((*pexpr)[2]))))
		return false;
	CExpression *left = (*pexpr)[0], *right = (*pexpr)[1];
	CAutoRef<CColRefArray> outer(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CColRefArray> inner(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CExpressionArray> rest(extended ? GPOS_NEW(m_mp) CExpressionArray(m_mp) : nullptr);
	CAutoRef<CExpressionArray> keys(
		extended || typed ? GPOS_NEW(m_mp) CExpressionArray(m_mp) : nullptr);
	if (!CDSLMatchView::FSplitJoinPredicate((*pexpr)[2], left, outer.Value(),
			inner.Value(), rest.Value(), keys.Value()) ||
		!outer->Size() || (extended && !rest->Size()))
		return false;

	// A typed membership key must be the value itself, not the input to a cast.
	if (!extended && typed)
	{
		for (ULONG i = 0; i < keys->Size(); ++i)
		{
			CExpression *cmp = (*keys)[i];
			if (COperator::EopScalarCmp != cmp->Pop()->Eopid() ||
				COperator::EopScalarIdent != (*cmp)[0]->Pop()->Eopid() ||
				COperator::EopScalarIdent != (*cmp)[1]->Pop()->Eopid() ||
				!CPredicateUtils::FBuiltInComparisonIsVeryStrict(
					CScalarCmp::PopConvert(cmp->Pop())->MdIdOp()))
				return false;
		}
	}
	if (!m_pmatcher->FMatch((*pop)[0], left, pmodel) ||
		!(extended ? m_pmatcher->FMatch((*pop)[1], right, pmodel)
				   : CDSLProjMatcher(m_mp, m_pmatcher).FMatchMembershipInput(
						 pop, right, inner.Value(), pmodel)) ||
		!pmodel->FBind(symbols[0], outer.Value()))
		return false;

	if (extended)
	{
		CAutoRef<CExpression> residual(CPredicateUtils::PexprConjunction(m_mp, rest.Reset()));
		dslmatch::SJoinPredicate on(m_mp, left, right, residual.Value());
		if (!pmodel->FBind(symbols[1], inner.Value()) ||
			!on.FBind(m_pmatcher, pmodel, symbols, 2))
			return false;
		CAutoRef<CExpression> equality(CPredicateUtils::PexprConjunction(m_mp, keys.Reset()));
		if (!pmodel->FSetJoinPred(symbols[0], symbols[1], equality.Value(), true))
			return false;
	}
	return FStoreMembership(pmodel, symbols[0], pexpr);
}

BOOL
CDSLInSubMatcher::FMatchPushedDownInnerJoin(const CDSLOp *pop,
									 CExpression *pexpr,
									 CDSLModel *pmodel) const
{
	const CDSLRule *rule = m_pmatcher->Prule();
	const BOOL typed = nullptr != rule && rule->FUsesTypedBindings();
	if ((EdslopInnerJoin != (*pop)[0]->Edslop() &&
		 !(typed && EdslopInput == (*pop)[0]->Edslop())) ||
		COperator::EopLogicalInnerJoin != pexpr->Pop()->Eopid() ||
		3 != pexpr->Arity())
	{
		return false;
	}

	const auto eligible = [](CExpression *carrier) {
		if (COperator::EopLogicalSelect != carrier->Pop()->Eopid())
			return 3 == carrier->Arity();
		return 2 == carrier->Arity() &&
			dslmatch::FAnyConjunct((*carrier)[1], CDSLMatchView::FPlainEqAny);
	};
	const auto match = [&](CExpression *carrier, CExpression *input) {
		// Lifting IN can expose crossed joins and siblings to previously rejected rows.
		if (typed && !dslproperties::FQueryDemandInsensitive(input))
			return false;
		CAutoRef<CExpression> view(
			CDSLMatchView::PexprRebaseInSubCarrier(m_mp, carrier, input));
		// Constraints may refer to captures already bound above this route.
		CAutoRef<CDSLModel> probe(GPOS_NEW(m_mp) CDSLModel(m_mp));
		return view.Value() && pmodel->FCopyExpressionBindingsTo(probe.Value()) &&
			FMatch(pop, view.Value(), probe.Value()) &&
			(!rule || CDSLConstraintChecker(m_mp).FCheck(rule, probe.Value())) &&
			FMatch(pop, view.Value(), pmodel);
	};
	for (auto id : {COperator::EopLogicalLeftSemiApplyIn,
					COperator::EopLogicalLeftSemiJoin, COperator::EopLogicalSelect})
		if (CDSLMatchView::FVisitJoinSpine(m_mp, pexpr, id, eligible, match))
			return true;
	return false;
}

BOOL
CDSLInSubMatcher::FMatch(const CDSLOp *pop, CExpression *pexpr,
						 CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != pop);
	GPOS_ASSERT(EdslopInSubFilter == pop->Edslop());
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != pmodel);

	if (2 != pop->UlChildren() || nullptr == pop->Pdrgpsym() ||
		(1 != pop->Pdrgpsym()->Size() && 5 != pop->Pdrgpsym()->Size()))
	{
		return false;
	}
	const auto id = pexpr->Pop()->Eopid();
	if (COperator::EopLogicalLeftSemiJoin == id)
		return FMatchSemiJoin(pop, pexpr, pmodel);
	// Only the decorrelated semi join can bind a five-slot residual.
	if (5 == pop->Pdrgpsym()->Size()) return false;

	const CDSLRule *rule = m_pmatcher->Prule();
	const BOOL typed = rule && rule->FUsesTypedBindings();
	switch (id)
	{
		case COperator::EopLogicalInnerJoin:
			return FMatchPushedDownInnerJoin(pop, pexpr, pmodel);
		case COperator::EopLogicalSelect:
			return FMatchSelect(pop, pexpr, pmodel, typed);
		case COperator::EopLogicalLeftSemiApplyIn:
		case COperator::EopLogicalLeftSemiCorrelatedApplyIn:
			return FMatchApplyIn(pop, pexpr, pmodel, typed);
		case COperator::EopLogicalLeftSemiApply:
			break;
		default:
			return false;
	}

	// Recover the EXISTS view only for an origin-tagged Apply.
	if (3 != pexpr->Arity() || !CUtils::FScalarConstTrue((*pexpr)[2]) ||
		COperator::EopScalarSubqueryExists !=
			CLogicalApply::PopConvert(pexpr->Pop())->EopidOriginSubq())
		return false;
	(*pexpr)[1]->AddRef();
	CExpression *exists = GPOS_NEW(m_mp) CExpression(m_mp,
		GPOS_NEW(m_mp) CScalarSubqueryExists(m_mp), (*pexpr)[1]);
	(*pexpr)[0]->AddRef();
	CAutoRef<CExpression> view(GPOS_NEW(m_mp) CExpression(m_mp,
		GPOS_NEW(m_mp) CLogicalSelect(m_mp), (*pexpr)[0], exists));
	return FMatchCorrelatedExists(pop, view.Value(), pmodel);
}

BOOL
CDSLInSubMatcher::FMatchApplyIn(const CDSLOp *pop, CExpression *pexpr,
								CDSLModel *pmodel, BOOL typed) const
{
	if (3 != pexpr->Arity()) return false;
	CExpression *predicate = (*pexpr)[2];
	if (typed && CUtils::FScalarConstTrue(predicate))
	{
		// A pushed comparison may move only with demand-safe siblings.
		if (!dslproperties::FQueryDemandInsensitive((*pexpr)[1])) return false;
		CAutoRef<CExpression> view(CDSLMatchView::PexprApplyInPredicate(m_mp, pexpr));
		return view.Value() && FMatchApplyIn(pop, view.Value(), pmodel, typed);
	}
	const auto *apply = CLogicalApply::PopConvert(pexpr->Pop());
	const auto *selected = apply->PdrgPcrInner();
	if (COperator::EopScalarSubqueryAny != apply->EopidOriginSubq() ||
		!selected || 1 != selected->Size() || COperator::EopScalarCmp != predicate->Pop()->Eopid())
		return false;

	if (!typed)
	{
		if (COperator::EopLogicalLeftSemiApplyIn != pexpr->Pop()->Eopid() ||
			IMDType::EcmptEq != CScalarCmp::PopConvert(predicate->Pop())->ParseCmpType())
			return false;
		CAutoRef<CColRefSet> used(GPOS_NEW(m_mp) CColRefSet(m_mp, *predicate->DeriveUsedColumns()));
		used->Exclude((*pexpr)[1]->DeriveOutputColumns());
		CAutoRef<CColRefArray> attrs(used->Pdrgpcr(m_mp));
		const auto *symbol = (*pop->Pdrgpsym())[0];
		return attrs->Size() && pmodel->FBind(symbol, attrs.Value()) &&
			m_pmatcher->FMatch((*pop)[0], (*pexpr)[0], pmodel) &&
			FMatchInner(pop, (*pexpr)[1], (*selected)[0], pmodel) &&
			FStoreMembership(pmodel, symbol, pexpr);
	}
	// Re-expose the origin-tagged membership value, then use the same
	// selected-column and demand checks as the scalar representation.
	if (2 != predicate->Arity()) return false;
	CAutoRef<CScalarCmp> commuted;
	ULONG inner_side = 1;
	if (CUtils::FScalarIdent((*predicate)[0], (*selected)[0]))
	{
		inner_side = 0;
		commuted = CScalarCmp::PopConvert(predicate->Pop())->PopCommutedOp(m_mp);
		if (nullptr == commuted.Value()) return false;
	}
	if (!CUtils::FScalarIdent((*predicate)[inner_side], (*selected)[0])) return false;
	const auto *comparison = nullptr == commuted.Value()
		? CScalarCmp::PopConvert(predicate->Pop()) : commuted.Value();
	comparison->MdIdOp()->AddRef();
	(*pexpr)[0]->AddRef();
	(*pexpr)[1]->AddRef();
	(*predicate)[1 - inner_side]->AddRef();
	CExpression *view = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp),
		(*pexpr)[0], GPOS_NEW(m_mp) CExpression(m_mp,
			GPOS_NEW(m_mp) CScalarSubqueryAny(m_mp, comparison->MdIdOp(),
				GPOS_NEW(m_mp) CWStringConst(m_mp, comparison->Pstr()->GetBuffer()), (*selected)[0]),
			(*pexpr)[1], (*predicate)[1 - inner_side]));
	const BOOL matched = FMatchSelect(pop, view, pmodel, true);
	view->Release();
	return matched;
}

BOOL
CDSLInSubMatcher::FMatchSelect(const CDSLOp *pop, CExpression *pexpr,
							   CDSLModel *pmodel, BOOL typed) const
{
	if (2 != pexpr->Arity()) return false;
	CExpression *predicate = (*pexpr)[1];
	if (dslmatch::FAnyConjunct(predicate, CDSLMatchView::FDirectExists))
		return FMatchCorrelatedExists(pop, pexpr, pmodel);
	// Peeling even one ANY moves its siblings into the outer input.
	if (typed && !dslproperties::FQueryDemandInsensitive(predicate)) return false;

	// Match the pattern's left spine against sibling ANY terms in source order.
	// Probe in isolation so an incompatible term cannot pollute other bindings.
	CAutoRef<CExpressionArray> rest(CPredicateUtils::PdrgpexprConjuncts(m_mp, predicate));
	CAutoRef<CExpressionArray> chosen(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	const CDSLOp *base = pop;
	while (EdslopInSubFilter == base->Edslop())
	{
		if (2 != base->UlChildren() || !base->Pdrgpsym() || 1 != base->Pdrgpsym()->Size())
			return false;
		CExpression *any = dslmatch::PexprTakeFirst(rest.Value(), [&](CExpression *term) {
			if (!CDSLMatchView::FPlainEqAny(term)) return false;
			if (typed && (COperator::EopScalarIdent != (*term)[1]->Pop()->Eopid() ||
				!(*pexpr)[0]->DeriveOutputColumns()->ContainsAll((*term)[1]->DeriveUsedColumns())))
				return false;
			CAutoRef<CDSLModel> probe(GPOS_NEW(m_mp) CDSLModel(m_mp));
			return FMatchInner(base, (*term)[0], CScalarSubqueryAny::PopConvert(term->Pop())->Pcr(),
							   probe.Value());
		});
		if (!any) return false;
		chosen->Append(any);
		base = (*base)[0];
	}

	CAutoRef<CExpression> outer(dslmatch::PexprResidualInput(m_mp, (*pexpr)[0], rest.Reset()));
	if (!m_pmatcher->FMatch(base, outer.Value(), pmodel)) return false;

	for (ULONG i = 0; i < chosen->Size(); ++i, pop = (*pop)[0])
	{
		CExpression *any = (*chosen)[i];
		const CDSLSymbol *attrs = (*pop->Pdrgpsym())[0];
		if (!FMatchInner(pop, (*any)[0], CScalarSubqueryAny::PopConvert(any->Pop())->Pcr(), pmodel) ||
			!FBindOuterAttrs(pop, (*any)[1], pmodel) ||
			!pmodel->FSetInSubPred(attrs, CDSLMatchView::PexprQuantifiedComparison(m_mp, any)))
			return false;
		if (typed)
		{
			// A target IN needs the selected value in addition to its comparison.
			any->AddRef();
			if (!pmodel->FSetInSubCarrier(attrs, any)) return false;
		}
	}
	return true;
}

// EOF
