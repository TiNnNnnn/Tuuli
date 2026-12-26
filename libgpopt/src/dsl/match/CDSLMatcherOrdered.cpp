#include "gpopt/dsl/CDSLMatcher.h"

#include "gpopt/base/CDistributionSpecHashed.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/COrderSpec.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarWindowFunc.h"
#include "gpopt/optimizer/COptimizerConfig.h"
#include "gpos/common/CAutoRef.h"

using namespace gpopt;

namespace
{
// RowNumber and Window use the same ordered PARTITION BY and ORDER BY ports.
// Expression distribution keys cannot be bound to a list of column identities.
BOOL
FBindWindowSpec(CMemoryPool *mp, const CDSLSymbolArray *symbols,
				CLogicalSequenceProject *window, CDSLModel *model)
{
	CAutoRef<CColRefArray> partition(GPOS_NEW(mp) CColRefArray(mp));
	auto *distribution = window->Pds();
	if (CDistributionSpec::EdtHashed == distribution->Edt())
	{
		auto *keys = CDistributionSpecHashed::PdsConvert(distribution)->Pdrgpexpr();
		for (ULONG i = 0; i < keys->Size(); ++i)
		{
			COperator *key = (*keys)[i]->Pop();
			if (COperator::EopScalarIdent != key->Eopid()) return false;
			partition.Value()->Append(const_cast<CColRef *>(CScalarIdent::PopConvert(key)->Pcr()));
		}
	}
	else if (CDistributionSpec::EdtSingleton != distribution->Edt())
	{
		return false;
	}
	return model->FBind((*symbols)[0], partition.Value()) &&
		model->FBind((*symbols)[1], window->Pdrgpos());
}
}  // namespace

BOOL
CDSLMatcher::FMatchSortView(const CDSLOp *popSort,
							CExpression *pexprChild, const COrderSpec *pos,
							CDSLModel *pmodel) const
{
	GPOS_ASSERT(EdslopSort == popSort->Edslop());
	if (1 != popSort->UlChildren() || nullptr == popSort->Pdrgpsym() ||
		1 != popSort->Pdrgpsym()->Size())
	{
		return false;
	}
	// The typed source contract requires keys in this input's row schema.
	// Checking only the rebuilt target misses eliminating rewrites. Preserve
	// the legacy attribute-only matcher's domain until its rules are migrated.
	if (nullptr != m_prule && m_prule->FUsesTypedBindings())
		for (ULONG i = 0; i < pos->UlSortColumns(); ++i)
			if (!pexprChild->DeriveOutputColumns()->FMember(pos->Pcr(i)))
				return false;
	if (EdslsortSpec == popSort->Edslsort())
	{
		if (EdslsymOrder != (*popSort->Pdrgpsym())[0]->Esymkind())
			return false;
		COrderSpecArray *orders = GPOS_NEW(m_mp) COrderSpecArray(m_mp);
		const_cast<COrderSpec *>(pos)->AddRef();
		orders->Append(const_cast<COrderSpec *>(pos));
		const BOOL bound = pmodel->FBind((*popSort->Pdrgpsym())[0], orders);
		orders->Release();
		return bound && FMatch((*popSort)[0], pexprChild, pmodel);
	}
	if (popSort->Edslsort() != CDSLMatchView::EdslsortDefault(pos) ||
		EdslsymAttrs != (*popSort->Pdrgpsym())[0]->Esymkind())
		return false;

	CColRefArray *pdrgpcr = GPOS_NEW(m_mp) CColRefArray(m_mp);
	for (ULONG ul = 0; ul < pos->UlSortColumns(); ul++)
	{
		pdrgpcr->Append(const_cast<CColRef *>(pos->Pcr(ul)));
	}
	BOOL fBound = pmodel->FBind((*popSort->Pdrgpsym())[0], pdrgpcr);
	pdrgpcr->Release();
	return fBound && FMatch((*popSort)[0], pexprChild, pmodel);
}

BOOL
CDSLMatcher::FMatchOrderLimit(const CDSLOp *pop, CExpression *pexpr,
							  CDSLModel *pmodel) const
{
	CDSLMatchView::SOrderLimit view;
	if (!CDSLMatchView::FOrderLimit(pexpr, &view))
	{
		return false;
	}

	if (EdslopSort == pop->Edslop())
	{
		return !view.m_fHasLimit &&
			FMatchSortView(pop, view.m_pexprChild, view.m_pos, pmodel);
	}

	GPOS_ASSERT(EdslopLimit == pop->Edslop());
	if (!view.m_fHasLimit || 1 != pop->UlChildren() ||
		nullptr == pop->Pdrgpsym() || 2 != pop->Pdrgpsym()->Size())
	{
		return false;
	}

	// DSL positional order is Limit<count offset>; ORCA child order is
	// relational, offset, count.
	if (!FMatchExpression((*pop->Pdrgpsym())[0], view.m_pexprCount, pmodel) ||
		!FMatchExpression((*pop->Pdrgpsym())[1], view.m_pexprOffset, pmodel))
	{
		return false;
	}

	const CDSLOp *popChild = (*pop)[0];
	if (EdslopSort == popChild->Edslop())
	{
		// One fused ORCA node is the canonical view Limit(Sort(child)).
		return FMatchSortView(popChild, view.m_pexprChild, view.m_pos, pmodel);
	}

	// A plain DSL Limit carries no ordering. Do not silently consume an order
	// property which the target side would be unable to reconstruct.
	return view.m_pos->IsEmpty() &&
		   FMatch(popChild, view.m_pexprChild, pmodel);
}

BOOL
CDSLMatcher::FMatchWindow(const CDSLOp *pop, CExpression *pexpr,
					  CDSLModel *pmodel) const
{
	const BOOL fFrame = EdslopWindowFrame == pop->Edslop();
	if ((!fFrame && EdslopWindowRows != pop->Edslop()) ||
		COperator::EopLogicalSequenceProject != pexpr->Pop()->Eopid() ||
		2 != pexpr->Arity() || 1 != pop->UlChildren() ||
		nullptr == pop->Pdrgpsym() ||
		(fFrame ? 4 : 3) != pop->Pdrgpsym()->Size())
	{
		return false;
	}

	CLogicalSequenceProject *popWindow =
		CLogicalSequenceProject::PopConvert(pexpr->Pop());
	if (fFrame != popWindow->FHasFrameSpecs())
	{
		return false;
	}

	auto *symbols = pop->Pdrgpsym();
	const auto *items = (*symbols)[fFrame ? 3 : 2];
	if (!FBindWindowSpec(m_mp, symbols, popWindow, pmodel) ||
		(fFrame && !pmodel->FBind((*symbols)[2], popWindow->Pdrgpwf())) ||
		!FMatchExpression(items, (*pexpr)[1], pmodel))
	{
		return false;
	}
	pexpr->AddRef();
	return pmodel->FSetWindowCarrier(items, pexpr) && FMatch((*pop)[0], (*pexpr)[0], pmodel);
}

BOOL
CDSLMatcher::FMatchRowNumber(const CDSLOp *pop, CExpression *pexpr,
							  CDSLModel *pmodel) const
{
	if (EdslopRowNumber != pop->Edslop() || 1 != pop->UlChildren() ||
		nullptr == pop->Pdrgpsym() || 3 != pop->Pdrgpsym()->Size() ||
		COperator::EopLogicalSequenceProject != pexpr->Pop()->Eopid() ||
		2 != pexpr->Arity())
	{
		return false;
	}
	CLogicalSequenceProject *popWindow =
		CLogicalSequenceProject::PopConvert(pexpr->Pop());
	CExpression *pexprList = (*pexpr)[1];
	if (COperator::EsptypeGlobalOneStep != popWindow->Pspt() || popWindow->FHasFrameSpecs() ||
		COperator::EopScalarProjectList != pexprList->Pop()->Eopid() ||
		1 != pexprList->Arity() ||
		COperator::EopScalarProjectElement != (*pexprList)[0]->Pop()->Eopid() ||
		1 != (*pexprList)[0]->Arity() ||
		COperator::EopScalarWindowFunc != (*(*pexprList)[0])[0]->Pop()->Eopid() ||
		0 != (*(*pexprList)[0])[0]->Arity())
	{
		return false;
	}
	CScalarWindowFunc *popFunc = CScalarWindowFunc::PopConvert(
		(*(*pexprList)[0])[0]->Pop());
	CColRef *rank = CScalarProjectElement::PopConvert((*pexprList)[0]->Pop())->Pcr();
	// The DSL binds only partition, order and rank. Other execution modes cannot round-trip.
	if (CScalarWindowFunc::EwsImmediate != popFunc->Ews() ||
		popFunc->IsDistinct() || popFunc->IsStarArg() || popFunc->IsSimpleAgg() ||
		popFunc->FAgg() || 0 != popFunc->GetNullTreatment() ||
		IMDType::EtiInt8 != rank->RetrieveType()->GetDatumType() ||
		!rank->RetrieveType()->MDId()->Equals(popFunc->MdidType()) ||
		rank->TypeModifier() != popFunc->TypeModifier() ||
		!IMDId::MDIdCompare(
			popFunc->FuncMdId(), COptCtxt::PoctxtFromTLS()
									->GetOptimizerConfig()
									->GetWindowOids()
									->MDIdRowNumber()))
	{
		return false;
	}

	auto *symbols = pop->Pdrgpsym();
	if (!FBindWindowSpec(m_mp, symbols, popWindow, pmodel) ||
		!CDSLConstraintChecker(m_mp).FRankInputAllowed(m_prule, (*symbols)[2], (*pexpr)[0],
			pmodel->PdrgpcrAttrs((*symbols)[0]))) return false;
	CAutoRef<CColRefArray> output(GPOS_NEW(m_mp) CColRefArray(m_mp));
	output.Value()->Append(rank);
	return pmodel->FBind((*symbols)[2], output.Value()) && FMatch((*pop)[0], (*pexpr)[0], pmodel);
}
