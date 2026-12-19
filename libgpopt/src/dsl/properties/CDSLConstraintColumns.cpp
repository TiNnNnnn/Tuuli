// Column domains, ordered vectors and expression-list partitions.
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarProjectElement.h"

using namespace gpopt;

namespace
{
// Check the declared kind as well as the runtime binding before deferring a target.
BOOL
FColumnDomain(EDslSymbolKind kind, CRefCount *binding)
{
	if (EdslsymTable == kind)
	{
		auto *relation = dynamic_cast<CExpression *>(binding);
		return relation && relation->Pop()->FLogical();
	}
	return (EdslsymAttrs == kind || EdslsymSchema == kind) &&
		dynamic_cast<CColRefArray *>(binding);
}

// A derived vector must reuse the actual input columns, including their order.
template <class Visit>
BOOL
FSameColumnVector(CRefCount *binding, const Visit &visit)
{
	const auto *actual = dynamic_cast<CColRefArray *>(binding);
	ULONG pos = 0;
	auto match = [&](CColRef *column) {
		return pos < actual->Size() && (*actual)[pos++] == column;
	};
	return actual && visit(match) && pos == actual->Size();
}
}  // namespace

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckAttrsSub
//
//	@doc:
//		AttrsSub(a,x): x is an attrs, table/subtree, or schema symbol.
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckAttrsSub(const CDSLConstraint *pcon,
									  const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size())
	{
		return false;
	}

	const CDSLSymbol *psymAttrs = (*pdrgpsym)[0];
	const CDSLSymbol *psymSource = (*pdrgpsym)[1];
	if (EdslsymAttrs != psymAttrs->Esymkind() ||
		(EdslsymAttrs != psymSource->Esymkind() &&
		 EdslsymTable != psymSource->Esymkind() &&
		 EdslsymSchema != psymSource->Esymkind()))
	{
		return false;
	}

	// The builder checks target-side inputs when it materializes them.
	auto *binding = pmodel->PvalLookup(psymAttrs);
	if (!binding) return EdslsideTarget == psymAttrs->Eside();
	auto *attrs = dynamic_cast<CColRefArray *>(binding);
	if (!attrs) return false;
	auto *source = pmodel->PvalLookup(psymSource);
	if (!source) return EdslsideTarget == psymSource->Eside();
	if (!FColumnDomain(psymSource->Esymkind(), source)) return false;

	CAutoRef<CColRefSet> domain(CDSLColumnDomain::PcrsBinding(m_mp, source));
	for (ULONG i = 0; i < attrs->Size(); ++i)
	{
		if (!domain->FMember((*attrs)[i])) return false;
	}
	return true;
}

BOOL
CDSLConstraintChecker::FCheckAttrsSize(const CDSLConstraint *constraint,
									   const CDSLModel *model) const
{
	const auto *symbols = constraint->Pdrgpsym();
	if (symbols->Size() != 1 || (*symbols)[0]->Esymkind() != EdslsymAttrs)
		return false;
	const auto *attrs = (*symbols)[0];
	const auto *columns = model->PdrgpcrAttrs(attrs);
	const BOOL empty = EdslconAttrsEmpty == constraint->Edslcon();
	// Only an empty target can be constructed without an existing binding.
	if (!columns) return empty && EdslsideTarget == attrs->Eside();
	return empty == (0 == columns->Size());
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckOutputAttrs
//
//	@doc:
//		OutputAttrs(a,t): a is exactly t's logical output set. ORCA Get also
//		derives implicit system columns (ctid/xmin/etc.). Retain them only
//		when explicitly used; every ordinary output remains observable.
//		The attrs symbol is normally target-only, so matching leaves materialization
//		to CDSLInstantiator. Key requirements use the independent Unique constraint.
//		For expression lists, OutputAttrs is the exact ordered output vector.
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckOutputAttrs(const CDSLConstraint *pcon,
										 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		(EdslsymTable != (*pdrgpsym)[1]->Esymkind() &&
		 EdslsymExpr != (*pdrgpsym)[1]->Esymkind()))
	{
		return false;
	}

	const CDSLSymbol *psymAttrs = (*pdrgpsym)[0];
	if (EdslsymExpr == (*pdrgpsym)[1]->Esymkind())
	{
		CExpression *list = pmodel->PexprExpr((*pdrgpsym)[1]);
		CColRefArray *outputs = CDSLExprListUtils::PdrgpcrOutput(m_mp, list);
		if (nullptr == outputs) return false;
		CColRefArray *attrs = pmodel->PdrgpcrAttrs(psymAttrs);
		const BOOL valid = nullptr == attrs ? EdslsideTarget == psymAttrs->Eside()
			: CColRef::Equals(attrs, outputs);
		outputs->Release();
		return valid;
	}
	CExpression *pexprTable = pmodel->PexprTable((*pdrgpsym)[1]);
	if (nullptr == pexprTable)
	{
		return false;
	}

	CColRefArray *pdrgpcrAttrs = pmodel->PdrgpcrAttrs(psymAttrs);
	if (nullptr == pdrgpcrAttrs)
	{
		return EdslsideTarget == psymAttrs->Eside();
	}

	CColRefSet *pcrsLogicalOutput = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CColRefSetIter iter(*pexprTable->DeriveOutputColumns());
	while (iter.Advance())
	{
		if (CDSLColumnDomain::FObservable(iter.Pcr()))
		{
			pcrsLogicalOutput->Include(iter.Pcr());
		}
	}
	CColRefSet *pcrsAttrs = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsAttrs->Include(pdrgpcrAttrs);
	const BOOL fEqual = pcrsLogicalOutput->Equals(pcrsAttrs);
	pcrsLogicalOutput->Release();
	pcrsAttrs->Release();
	return fEqual;
}

BOOL
CDSLConstraintChecker::FCheckSchemaFromAttrs(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymSchema != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CColRefArray *pdrgpcrAttrs =
		pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
	if (nullptr == pdrgpcrAttrs)
	{
		return EdslsideTarget == (*pdrgpsym)[1]->Eside();
	}
	CColRefArray *pdrgpcrSchema =
		pmodel->PdrgpcrSchema((*pdrgpsym)[0]);
	if (nullptr == pdrgpcrSchema)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	return CColRef::Equals(pdrgpcrSchema, pdrgpcrAttrs);
}

BOOL
CDSLConstraintChecker::FCheckFuncAttrs(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymFunc != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CExpressionArray *pdrgpexprFuncs =
		pmodel->PdrgpexprFunc((*pdrgpsym)[1]);
	if (nullptr == pdrgpexprFuncs)
	{
		return false;
	}
	CColRefArray *pdrgpcrAttrs =
		pmodel->PdrgpcrAttrs((*pdrgpsym)[0]);
	if (nullptr == pdrgpcrAttrs)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	CColRefSet *pcrsExpected = GPOS_NEW(m_mp) CColRefSet(m_mp);
	for (ULONG ul = 0; ul < pdrgpexprFuncs->Size(); ul++)
	{
		pcrsExpected->Include((*pdrgpexprFuncs)[ul]->DeriveUsedColumns());
	}
	CColRefSet *pcrsActual = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsActual->Include(pdrgpcrAttrs);
	const BOOL fMatches = pcrsExpected->Equals(pcrsActual);
	pcrsExpected->Release();
	pcrsActual->Release();
	return fMatches;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckAttrsIntersect
//
//	@doc:
//		Validate the generic ordered column-vector intersection relation. The
//		output is commonly target-side and therefore unbound while matching; in
//		that case the instantiator materializes the same relation lazily.
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckAttrsIntersect(const CDSLConstraint *pcon,
										 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size())
	{
		return false;
	}
	const CDSLSymbol *psymOut = (*pdrgpsym)[0];
	const CDSLSymbol *psymInput = (*pdrgpsym)[1];
	const CDSLSymbol *psymDomain = (*pdrgpsym)[2];
	if ((EdslsymAttrs != psymOut->Esymkind() &&
		 EdslsymSchema != psymOut->Esymkind()) ||
		(psymOut->Esymkind() != psymInput->Esymkind() &&
		 EdslsymTable != psymInput->Esymkind()))
	{
		return false;
	}

	auto *source = pmodel->PvalLookup(psymInput);
	auto *binding = pmodel->PvalLookup(psymDomain);
	if (!FColumnDomain(psymInput->Esymkind(), source) ||
		!FColumnDomain(psymDomain->Esymkind(), binding))
		return false;

	auto *output = pmodel->PvalLookup(psymOut);
	if (!output) return EdslsideTarget == psymOut->Eside();

	auto *relation = dynamic_cast<CExpression *>(source);
	CAutoRef<CColRefArray> columns(relation ? relation->DeriveOutputColumns()->Pdrgpcr(m_mp) : nullptr);
	auto *input = relation ? columns.Value() : static_cast<CColRefArray *>(source);
	CAutoRef<CColRefSet> domain(CDSLColumnDomain::PcrsBinding(m_mp, binding));
	return FSameColumnVector(output, [&](const auto &match) {
		return CDSLColumnDomain::FVisitIntersect(input, domain.Value(), match);
	});
}

BOOL
CDSLConstraintChecker::FCheckAttrsUnion(const CDSLConstraint *pcon,
									 const CDSLModel *pmodel) const
{
	const auto *symbols = pcon->Pdrgpsym();
	if (3 != symbols->Size() || !CDSLConstraintKindTable::FUnionSignature(pcon->Edslcon(),
			(*symbols)[0]->Esymkind(), (*symbols)[1]->Esymkind(), (*symbols)[2]->Esymkind()))
		return false;
	auto *left = dynamic_cast<CColRefArray *>(pmodel->PvalLookup((*symbols)[1]));
	auto *right = dynamic_cast<CColRefArray *>(pmodel->PvalLookup((*symbols)[2]));
	if (!left || !right) return false;

	auto *output = pmodel->PvalLookup((*symbols)[0]);
	if (!output) return EdslsideTarget == (*symbols)[0]->Eside();
	return FSameColumnVector(output, [&](const auto &match) {
		return CDSLColumnDomain::FVisitUnion(m_mp, left, right, match);
	});
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckExprConcat
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckExprConcat(const CDSLConstraint *pcon,
									 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size() ||
		EdslsymExpr != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymExpr != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymExpr != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}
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
	CExpression *pexprExpected = CDSLExprListUtils::PexprConcat(
		m_mp, pexprLeft, pexprRight);
	const BOOL fMatches = nullptr != pexprExpected &&
		CDSLMatchView::FSameCapturedExpression(pexprOut, pexprExpected);
	CRefCount::SafeRelease(pexprExpected);
	return fMatches;
}

BOOL
CDSLConstraintChecker::FCheckExprNulls(const CDSLConstraint *pcon,
								   const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size() ||
		EdslsymExpr != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}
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
CDSLConstraintChecker::FCheckExprSplit(const CDSLConstraint *pcon,
									const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (4 != pdrgpsym->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < 4; ul++)
	{
		if (EdslsymExpr != (*pdrgpsym)[ul]->Esymkind())
		{
			return false;
		}
	}
	CExpression *pexprUpper = pmodel->PexprExpr((*pdrgpsym)[2]);
	CExpression *pexprLower = pmodel->PexprExpr((*pdrgpsym)[3]);
	CExpression *pexprMerged = nullptr;
	CExpression *pexprResidual = nullptr;
	if (!CDSLExprListUtils::FSplit(m_mp, pexprUpper, pexprLower,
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
