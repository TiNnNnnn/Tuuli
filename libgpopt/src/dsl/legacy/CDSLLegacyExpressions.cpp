// V1 expression constraints can check captured results as well as build targets.
#include "CDSLLegacyExpressions.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/ir/CDSLOpTraversal.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "../scalar/CDSLBoolean.h"

using namespace gpopt;

const char *
dsllegacy::SzExpressionError(EDslConstraintKind kind, const CDSLSymbolArray *ports)
{
	if (kind == EdslconSentinel || !ports || ports->Size() != CDSLConstraintKindTable::UlArity(kind))
		return "invalid legacy expression arity";
	auto all = [&](EDslSymbolKind type, ULONG start = 0) {
		for (ULONG i = start; i < ports->Size(); ++i)
			if ((*ports)[i]->Esymkind() != type) return false;
		return true;
	};
	switch (kind)
	{
		case EdslconPredicateAnd:
			return all(EdslsymPred) ? nullptr : "PredicateAnd expects predicate symbols";
		case EdslconPredicateNotTrue:
		case EdslconPredicateNot:
			return all(EdslsymPred) ? nullptr : "predicate negation expects predicate symbols";
		case EdslconPredicateNullSafeEq:
			return (*ports)[0]->Esymkind() == EdslsymPred && all(EdslsymAttrs, 1)
				? nullptr : "PredicateNullSafeEq expects a predicate and two attrs symbols";
		case EdslconExprNulls:
			return (*ports)[0]->Esymkind() == EdslsymExpr && all(EdslsymAttrs, 1)
				? nullptr : "ExprNulls expects an expression list and two attrs symbols";
		case EdslconExprConcat:
		case EdslconExprSplit:
			return all(EdslsymExpr) ? nullptr : "list composition expects expression lists";
		default:
			return "unknown legacy expression";
	}
}

namespace
{
BOOL
FTargetContainsSymbol(const CDSLOp *op,
					  const CDSLExpressionDefinitions *definitions,
					  const CDSLSymbol *symbol)
{
	if (nullptr == definitions || nullptr == symbol)
		return false;
	return dslir::FAnyOp(op, [definitions, symbol](const CDSLOp &node) {
		const auto *ports = node.Pdrgpsym();
		for (ULONG i = 0; i < ports->Size(); ++i)
		{
			const auto *port = (*ports)[i];
			if (port == symbol || definitions->FUses(port, symbol))
				return true;
		}
		return false;
	});
}

BOOL
FBindPredicateAnd(CMemoryPool *mp, const CDSLRule *rule, const CDSLSymbolArray *ports,
                  CDSLModel *model, CDSLInstantiator &materializer)
{
	const auto *output = (*ports)[0];
	if (EdslsideTarget != output->Eside() ||
		!FTargetContainsSymbol(rule->PfragTgt()->PopRoot(), rule->Pexprdefs(), output))
		return false;
	auto *lhs = model->PexprPred((*ports)[1]);
	auto *rhs = model->PexprPred((*ports)[2]);
	if (!lhs || !rhs) return false;

	CAutoRef<CExpression> left(materializer.PexprInstantiateBinding(rule, (*ports)[1], model));
	CAutoRef<CExpression> right(materializer.PexprInstantiateBinding(rule, (*ports)[2], model));
	if (!left.Value() || !right.Value()) return false;
	const BOOL aliased = left.Value() != lhs || right.Value() != rhs;
	CAutoRef<CExpression> result(dslscalar::PexprBooleanConnective(
		mp, left.Reset(), right.Reset(), true));

	auto *existing = model->PexprPred(output);
	if (existing && !CDSLMatchView::FSameCapturedExpression(existing, result.Value())) return false;
	// An alias may have a separate capture. Both views must agree on the conjunction.
	if (aliased)
	{
		lhs->AddRef();
		rhs->AddRef();
		CAutoRef<CExpression> expected(dslscalar::PexprBooleanConnective(mp, lhs, rhs, true));
		if (!CDSLMatchView::FSameCapturedExpression(existing ? existing : result.Value(), expected.Value()))
			return false;
	}
	return existing || model->FBindDerived(output, result.Value());
}

BOOL
FCheckPredicateNegation(CMemoryPool *mp, const CDSLSymbolArray *pdrgpsym, const CDSLModel *pmodel,
                         BOOL notTrue)
{
	CExpression *pexprInput = pmodel->PexprPred((*pdrgpsym)[1]);
	if (nullptr == pexprInput)
	{
		return false;
	}
	CExpression *pexprResult = pmodel->PexprPred((*pdrgpsym)[0]);
	if (nullptr == pexprResult)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	pexprInput->AddRef();
	CAutoRef<CExpression> expected(dslscalar::PexprBuildNegation(mp, pexprInput, notTrue));
	return CDSLMatchView::FSameCapturedExpression(pexprResult, expected.Value());
}

BOOL
FCheckPredicateNullSafeEq(CMemoryPool *mp, const CDSLSymbolArray *pdrgpsym, const CDSLModel *pmodel)
{
	CColRefArray *pdrgpcrLeft = pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
	CColRefArray *pdrgpcrRight = pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
	if (!CDSLMatchView::FNullSafeEqComparableColumns(pdrgpcrLeft, pdrgpcrRight))
	{
		return false;
	}
	CExpression *pexprBound = pmodel->PexprPred((*pdrgpsym)[0]);
	if (nullptr == pexprBound)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	CAutoRef<CExpression> expected(CPredicateUtils::PexprINDFConjunction(mp, pdrgpcrLeft, pdrgpcrRight));
	return CDSLMatchView::FSameCapturedExpression(pexprBound, expected.Value());
}

BOOL
FCheckExprConcat(CMemoryPool *mp, const CDSLSymbolArray *pdrgpsym, const CDSLModel *pmodel)
{
	CExpression *pexprOut = pmodel->PexprExpr((*pdrgpsym)[0]);
	CExpression *pexprLeft = pmodel->PexprExpr((*pdrgpsym)[1]);
	CExpression *pexprRight = pmodel->PexprExpr((*pdrgpsym)[2]);
	if (nullptr == pexprLeft || nullptr == pexprRight ||
		COperator::EopScalarProjectList != pexprLeft->Pop()->Eopid() ||
		COperator::EopScalarProjectList != pexprRight->Pop()->Eopid())
	{
		return false;
	}

	// A parent SRF cannot be flattened into a child layer that also contains an
	// SRF: doing so changes the row-expansion product. This is the same semantic
	// boundary enforced by ORCA's native project collapse, expressed once in the
	// generic list-composition primitive.
	if (!CDSLExprListUtils::FConcatSafe(pexprLeft, pexprRight))
	{
		return false;
	}
	if (nullptr == pexprOut)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	CAutoRef<CExpression> expected(CDSLExprListUtils::PexprConcat(mp, pexprLeft, pexprRight));
	return expected.Value() && CDSLMatchView::FSameCapturedExpression(pexprOut, expected.Value());
}

BOOL
FCheckExprNulls(const CDSLSymbolArray *pdrgpsym, const CDSLModel *pmodel)
{
	CColRefArray *pdrgpcrTemplate = pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
	CExpression *pexpr = pmodel->PexprExpr((*pdrgpsym)[0]);
	CColRefArray *pdrgpcrOutput = pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
	if (nullptr == pdrgpcrTemplate)
	{
		return false;
	}
	if (nullptr == pexpr && nullptr == pdrgpcrOutput)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside() &&
			EdslsideTarget == (*pdrgpsym)[2]->Eside();
	}
	if (nullptr == pexpr || nullptr == pdrgpcrOutput ||
		COperator::EopScalarProjectList != pexpr->Pop()->Eopid() ||
		pexpr->Arity() != pdrgpcrTemplate->Size() ||
		pexpr->Arity() != pdrgpcrOutput->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		CExpression *pexprElem = (*pexpr)[ul];
		CColRef *pcrTemplate = (*pdrgpcrTemplate)[ul];
		CColRef *pcrOutput = (*pdrgpcrOutput)[ul];
		// Native type-specific NULL datums may have the default typmod;
		// the generated output column must still retain the template's typmod.
		if (COperator::EopScalarProjectElement != pexprElem->Pop()->Eopid() ||
			1 != pexprElem->Arity() ||
			CScalarProjectElement::PopConvert(pexprElem->Pop())->Pcr() != pcrOutput ||
			COperator::EopScalarConst != (*pexprElem)[0]->Pop()->Eopid() ||
			!CScalarConst::PopConvert((*pexprElem)[0]->Pop())->GetDatum()->IsNull() ||
			!pcrOutput->RetrieveType()->MDId()->Equals(
				CScalarConst::PopConvert((*pexprElem)[0]->Pop())->MdidType()) ||
			!pcrTemplate->RetrieveType()->MDId()->Equals(
				pcrOutput->RetrieveType()->MDId()) ||
			pcrTemplate->TypeModifier() != pcrOutput->TypeModifier())
		{
			return false;
		}
	}
	return true;
}

BOOL
FCheckExprSplit(CMemoryPool *mp, const CDSLSymbolArray *pdrgpsym, const CDSLModel *pmodel)
{
	CExpression *pexprUpper = pmodel->PexprExpr((*pdrgpsym)[2]);
	CExpression *pexprLower = pmodel->PexprExpr((*pdrgpsym)[3]);
	CExpression *pexprMerged = nullptr;
	CExpression *pexprResidual = nullptr;
	if (!CDSLExprListUtils::FSplit(mp, pexprUpper, pexprLower,
									&pexprMerged, &pexprResidual))
	{
		return false;
	}
	CExpression *pexprBoundMerged = pmodel->PexprExpr((*pdrgpsym)[0]);
	CExpression *pexprBoundResidual = pmodel->PexprExpr((*pdrgpsym)[1]);
	const BOOL fMergedValid = nullptr == pexprBoundMerged
		? EdslsideTarget == (*pdrgpsym)[0]->Eside()
		: CDSLMatchView::FSameCapturedExpression(pexprBoundMerged, pexprMerged);
	const BOOL fResidualValid = nullptr == pexprBoundResidual
		? EdslsideTarget == (*pdrgpsym)[1]->Eside()
		: CDSLMatchView::FSameCapturedExpression(pexprBoundResidual, pexprResidual);
	pexprMerged->Release();
	pexprResidual->Release();
	return fMergedValid && fResidualValid;
}

}  // namespace

BOOL
dsllegacy::FCheckExpression(CMemoryPool *mp, const CDSLRule *rule, const CDSLConstraint *constraint,
                            CDSLModel *model, CDSLInstantiator &materializer)
{
	const auto kind = constraint->Edslcon();
	const auto *ports = constraint->Pdrgpsym();
	if (SzExpressionError(kind, ports)) return false;
	switch (kind)
	{
		case EdslconPredicateAnd:
			return FBindPredicateAnd(mp, rule, ports, model, materializer);
		case EdslconPredicateNotTrue:
		case EdslconPredicateNot:
			return FCheckPredicateNegation(mp, ports, model, EdslconPredicateNotTrue == kind);
		case EdslconPredicateNullSafeEq:
			return FCheckPredicateNullSafeEq(mp, ports, model);
		case EdslconExprConcat:
			return FCheckExprConcat(mp, ports, model);
		case EdslconExprNulls:
			return FCheckExprNulls(ports, model);
		case EdslconExprSplit:
			return FCheckExprSplit(mp, ports, model);
		default:
			return false;
	}
}
