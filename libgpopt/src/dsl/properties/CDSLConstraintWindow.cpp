// Order, rank bounds and shared window-frame captures.
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalLimit.h"

using namespace gpopt;
using namespace gpnaucrates;

namespace
{
// A successful evaluation yields at most this many rows. Never use estimates.
ULLONG
UllRankRowBound(CExpression *input)
{
	switch (input->Pop()->Eopid())
	{
		case COperator::EopLogicalConstTableGet:
			return CLogicalConstTableGet::PopConvert(input->Pop())->Pdrgpdrgpdatum()->Size();
		case COperator::EopLogicalMaxOneRow:
			return 1;
		case COperator::EopLogicalUnion:
		case COperator::EopLogicalUnionAll:
		{
			if (input->Arity() < 2) return ullong_max;
			ULLONG total = 0;
			for (ULONG i = 0; i < input->Arity(); ++i)
			{
				const ULLONG rows = UllRankRowBound((*input)[i]);
				if (rows > lint_max - total) return ullong_max;
				total += rows;
			}
			return total;
		}
		case COperator::EopLogicalIntersect:
		case COperator::EopLogicalIntersectAll:
			return input->Arity() == 2
				? std::min(UllRankRowBound((*input)[0]), UllRankRowBound((*input)[1])) : ullong_max;
		case COperator::EopLogicalDifference:
		case COperator::EopLogicalDifferenceAll:
			return input->Arity() == 2 ? UllRankRowBound((*input)[0]) : ullong_max;
		case COperator::EopLogicalGbAgg:
		{
			const auto *agg = CLogicalGbAgg::PopConvert(input->Pop());
			// Empty keys produce at most one row. Each nonempty key group
			// consumes at least one input row and produces at most one row.
			if (!agg->FGlobal() || agg->FGeneratesDuplicates() || input->Arity() != 2 ||
				(*input)[1]->DeriveHasNonScalarFunction()) return ullong_max;
			return agg->Pdrgpcr()->Size() == 0 ? 1 : UllRankRowBound((*input)[0]);
		}
		case COperator::EopLogicalGet:
			return dslproperties::UllScanRowBound(input);
		case COperator::EopLogicalInnerJoin:
		{
			const ULLONG rows = dslproperties::UllScanRowBound(input);
			return rows != ullong_max && dslproperties::FQueryDemandInsensitive(input)
				? rows : ullong_max;
		}
		case COperator::EopLogicalLimit:
		{
			const auto *limit = CLogicalLimit::PopConvert(input->Pop());
			if (3 != input->Arity()) return ullong_max;
			LINT bound;
			if (limit->FGlobal() && limit->FHasCount() &&
				dslproperties::FNonnegativeLimitBound((*input)[2], &bound))
				return static_cast<ULLONG>(bound);
			return UllRankRowBound((*input)[0]);
		}
		case COperator::EopLogicalSelect:
		case COperator::EopLogicalProject:
		case COperator::EopLogicalSequenceProject:
			return 2 == input->Arity() && !(*input)[1]->DeriveHasNonScalarFunction()
				? UllRankRowBound((*input)[0]) : ullong_max;
		default:
			return ullong_max;
	}
}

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
										 CExpression *input) const
{
	if (nullptr == rule) return true;
	for (ULONG i = 0; i < rule->Pdrgpcon()->Size(); ++i)
	{
		const auto *guard = (*rule->Pdrgpcon())[i];
		if (EdslconErrorFree != guard->Edslcon()) continue;
		const auto *operand = (*guard->Pdrgpsym())[0];
		if (EdslsymRank != operand->Esymkind()) continue;
		if (rule->PsymBindingOrigin(operand) == rule->PsymBindingOrigin(rank))
			return UllRankRowBound(input) <= static_cast<ULLONG>(lint_max);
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
