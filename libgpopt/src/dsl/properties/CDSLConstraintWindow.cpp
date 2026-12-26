// Order, rank bounds and shared window-frame captures.
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLMatchView.h"

using namespace gpopt;
using namespace gpnaucrates;

namespace
{
BOOL
FDelayed(CWindowFrame::EFrameBoundary edge)
{
	return edge == CWindowFrame::EfbDelayedBoundedPreceding ||
		edge == CWindowFrame::EfbDelayedBoundedFollowing;
}
}  // namespace

BOOL
CDSLConstraintChecker::FEmptyOrder(const COrderSpecArray *orders)
{
	if (nullptr == orders) return false;
	for (ULONG i = 0; i < orders->Size(); i++)
		if (!(*orders)[i]->IsEmpty()) return false;
	return true;
}

BOOL
CDSLConstraintChecker::FCheckOrderEmpty(const CDSLConstraint *pcon,
										 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (1 != pdrgpsym->Size() ||
		EdslsymOrder != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}
	COrderSpecArray *pdrgpos = pmodel->PdrgposOrder((*pdrgpsym)[0]);
	return nullptr == pdrgpos
		? EdslsideTarget == (*pdrgpsym)[0]->Eside()
		: FEmptyOrder(pdrgpos);
}

BOOL
CDSLConstraintChecker::FRankInputAllowed(const CDSLRule *rule, const CDSLSymbol *rank,
										 CExpression *input, const CColRefArray *partition) const
{
	if (nullptr == rule) return true;
	for (ULONG i = 0; i < rule->Pdrgpcon()->Size(); ++i)
	{
		const auto *guard = (*rule->Pdrgpcon())[i];
		if (EdslconErrorFree != guard->Edslcon()) continue;
		const auto *operand = (*guard->Pdrgpsym())[0];
		if (EdslsymRank != operand->Esymkind()) continue;
		if (rule->PsymBindingOrigin(operand) == rule->PsymBindingOrigin(rank))
			return dslproperties::FRankBounded(input, partition);
	}
	return true;
}

BOOL
CDSLConstraintChecker::FCheckRankAttrs(const CDSLConstraint *pcon,
										const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymRank != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CColRefArray *pdrgpcrAttrs = pmodel->PdrgpcrAttrs((*pdrgpsym)[0]);
	CColRefArray *pdrgpcrRank = pmodel->PdrgpcrRank((*pdrgpsym)[1]);
	if (nullptr == pdrgpcrAttrs || nullptr == pdrgpcrRank)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside() ||
			EdslsideTarget == (*pdrgpsym)[1]->Eside();
	}
	return 1 == pdrgpcrRank->Size() &&
		CColRef::Equals(pdrgpcrAttrs, pdrgpcrRank);
}

BOOL
CDSLConstraintChecker::FCheckWindowFrame(const CDSLConstraint *constraint, CDSLModel *model) const
{
	const auto kind = constraint->Edslcon();
	const BOOL bounded = EdslconBoundedRowsFrame == kind;
	const BOOL rows = EdslconRowsFrame == kind;
	const auto *symbols = constraint->Pdrgpsym();
	if (symbols->Size() != (bounded || rows ? 3U : 1U) || (*symbols)[0]->Esymkind() != EdslsymFrame)
		return false;
	if (bounded || rows)
	{
		const auto bound = bounded ? EdslsymScalar : EdslsymFrameBound;
		if ((*symbols)[1]->Esymkind() != bound || (*symbols)[2]->Esymkind() != bound)
			return false;
	}
	const auto *frames = model->PdrgpwfFrame((*symbols)[0]);
	if (!frames || !frames->Size()) return false;

	// A repeated bound must match its original offset, including scalar metadata.
	auto bind = [&](ULONG index, CWindowFrame::EFrameBoundary edge, CExpression *offset) {
		const auto *symbol = (*symbols)[index];
		if (auto *value = model->PvalLookup(symbol))
			return static_cast<CDSLFrameBound *>(value)->Matches(edge, offset);
		CAutoRef<CDSLFrameBound> bound(GPOS_NEW(m_mp) CDSLFrameBound(edge, offset));
		return model->FBind(symbol, bound.Value());
	};
	CExpression *leading = nullptr;
	CExpression *trailing = nullptr;
	for (ULONG i = 0; i < frames->Size(); ++i)
	{
		auto *frame = (*frames)[i];
		if (CWindowFrame::IsEmpty(frame) ||
			(frame->Efes() != CWindowFrame::EfesNone && frame->Efes() != CWindowFrame::EfesNulls))
			return false;
		const auto start = frame->EfbLeading();
		const auto end = frame->EfbTrailing();
		auto *left = frame->PexprLeading();
		auto *right = frame->PexprTrailing();
		if (!bounded && !rows)
		{
			const auto expected = EdslconFullPartitionFrame == kind
				? CWindowFrame::EfbUnboundedFollowing : CWindowFrame::EfbCurrentRow;
			if (start != CWindowFrame::EfbUnboundedPreceding || end != expected || left || right)
				return false;
			continue;
		}
		if (frame->Efs() != CWindowFrame::EfsRows) return false;
		if (bounded)
		{
			if (start != CWindowFrame::EfbBoundedPreceding || end != CWindowFrame::EfbBoundedFollowing ||
				!left || !right || (leading && !CDSLMatchView::FSameCapturedExpression(leading, left)) ||
				(trailing && !CDSLMatchView::FSameCapturedExpression(trailing, right)))
				return false;
			leading = left;
			trailing = right;
		}
		else if (FDelayed(start) || FDelayed(end) || !bind(1, start, left) || !bind(2, end, right))
			return false;
	}
	return !bounded || (model->FBind((*symbols)[1], leading) && model->FBind((*symbols)[2], trailing));
}
