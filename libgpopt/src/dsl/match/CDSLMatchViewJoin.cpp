// Join key extraction, predicate scope and transient Apply/Join views.
#include "gpopt/dsl/CDSLMatchView.h"

#include <utility>
#include <vector>

#include "../CDSLExpressionTree.h"
#include "CDSLConjuncts.h"
#include "gpopt/base/CCastUtils.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/operators/CLogicalInnerJoin.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/xforms/CXformUtils.h"

using namespace gpopt;

namespace
{
CColRef *
PcrJoinKey(CExpression *operand)
{
	if (COperator::EopScalarIdent != operand->Pop()->Eopid())
	{
		if (!CCastUtils::FBinaryCoercibleCastedScId(operand))
			return nullptr;
		operand = (*operand)[0];
	}
	return const_cast<CColRef *>(CScalarIdent::PopConvert(operand->Pop())->Pcr());
}

BOOL
FAppendKey(CExpression *term, const CColRefSet *left, CColRefArray *lhs,
	CColRefArray *rhs)
{
	CColRef *a = PcrJoinKey((*term)[0]);
	CColRef *b = PcrJoinKey((*term)[1]);
	if (!a || !b)
		return false;
	const BOOL direct = left->FMember(a);
	if (direct == left->FMember(b))
		return false;
	lhs->Append(direct ? a : b);
	rhs->Append(direct ? b : a);
	return true;
}
}  // namespace

void
CDSLMatchView::ExtractPlainJoinKeys(CExpression *join, CColRefArray *lhs,
	CColRefArray *rhs)
{
	const auto *left = (*join)[0]->DeriveOutputColumns();
	dslmatch::FVisitConjuncts((*join)[2], [&](CExpression *term) {
		if (2 == term->Arity() && CPredicateUtils::FPlainEquality(term))
			FAppendKey(term, left, lhs, rhs);
		return true;
	});
}

BOOL
CDSLMatchView::FSplitJoinPredicate(CExpression *predicate, CExpression *left,
	CColRefArray *lhs, CColRefArray *rhs, CExpressionArray *residual,
	CExpressionArray *equalities)
{
	const auto *outputs = left->DeriveOutputColumns();
	return dslmatch::FVisitConjuncts(predicate, [&](CExpression *term) {
		const BOOL key = 2 == term->Arity() && CPredicateUtils::IsEqualityOp(term) &&
			FAppendKey(term, outputs, lhs, rhs);
		auto *dest = key ? equalities : residual;
		if (!dest)
			return key;
		// Preserve the original operator, casts and collation on the comparison.
		term->AddRef();
		dest->Append(term);
		return true;
	});
}

// A prebound vector orders whole equality pairs. Check both sides together so
// a commuted join cannot combine the first column of one pair with another.
BOOL
CDSLMatchView::FAlignJoinKeys(const CColRefArray *expectedLeft, const CColRefArray *expectedRight,
                             CColRefArray *left, CColRefArray *right, BOOL reorder)
{
	const ULONG size = left->Size();
	GPOS_ASSERT(size == right->Size());
	if ((nullptr == expectedLeft || expectedLeft->Equals(left)) &&
		(nullptr == expectedRight || expectedRight->Equals(right)))
		return true;
	if ((nullptr != expectedLeft && expectedLeft->Size() != size) ||
		(nullptr != expectedRight && expectedRight->Size() != size))
		return false;

	std::vector<BOOL> used(size, false);
	std::vector<std::pair<CColRef *, CColRef *>> ordered;
	for (ULONG i = 0; i < size; ++i)
	{
		ULONG match = size;
		for (ULONG j = 0; j < size; ++j)
		{
			if (used[j] || (nullptr != expectedLeft && (*expectedLeft)[i] != (*left)[j]) ||
				(nullptr != expectedRight && (*expectedRight)[i] != (*right)[j]))
				continue;
			if (match != size) return false;
			match = j;
		}
		if (match == size) return false;
		used[match] = true;
		if (reorder) ordered.emplace_back((*left)[match], (*right)[match]);
	}
	for (ULONG i = 0; i < ordered.size(); ++i)
	{
		left->Replace(i, ordered[i].first);
		right->Replace(i, ordered[i].second);
	}
	return true;
}

BOOL
CDSLMatchView::FLocalJoinPredicate(CExpression *join)
{
	const auto *left = (*join)[0]->DeriveOutputColumns();
	const auto *right = (*join)[1]->DeriveOutputColumns();
	CColRefSetIter used(*(*join)[2]->DeriveUsedColumns());
	while (used.Advance())
		if (!left->FMember(used.Pcr()) && !right->FMember(used.Pcr()))
			return false;
	return true;
}

CExpression *
CDSLMatchView::PexprRebaseInSubCarrier(CMemoryPool *mp,
									   CExpression *pexprCarrier,
									   CExpression *pexprRel)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pexprCarrier);
	GPOS_ASSERT(nullptr != pexprRel);

	const auto id = pexprCarrier->Pop()->Eopid();
	if (!((COperator::EopLogicalSelect == id && 2 == pexprCarrier->Arity()) ||
		  ((COperator::EopLogicalLeftSemiApplyIn == id ||
			COperator::EopLogicalLeftSemiJoin == id) && 3 == pexprCarrier->Arity())))
		return nullptr;

	pexprRel->AddRef();
	return dsltree::PexprWithChild(mp, pexprCarrier, 0, pexprRel);
}

CExpression *
CDSLMatchView::PexprApplyInPredicate(CMemoryPool *mp,
									CExpression *pexprApply)
{
	if (COperator::EopLogicalLeftSemiApplyIn !=
			pexprApply->Pop()->Eopid() ||
		3 != pexprApply->Arity() ||
		!CUtils::FScalarConstTrue((*pexprApply)[2]))
	{
		return nullptr;
	}

	CExpression *pexprSelect = (*pexprApply)[1];
	if (COperator::EopLogicalSelect != pexprSelect->Pop()->Eopid() ||
		2 != pexprSelect->Arity())
	{
		return nullptr;
	}

	CColRefArray *pdrgpcrInner =
		CLogicalLeftSemiApplyIn::PopConvert(pexprApply->Pop())->PdrgPcrInner();
	if (nullptr == pdrgpcrInner || 1 != pdrgpcrInner->Size())
	{
		return nullptr;
	}

	CAutoRef<CExpressionArray> conjuncts(
		CPredicateUtils::PdrgpexprConjuncts(mp, (*pexprSelect)[1]));
	const auto *outer = (*pexprApply)[0]->DeriveOutputColumns();
	ULONG selected = conjuncts->Size();
	for (ULONG i = 0; i < conjuncts->Size(); ++i)
	{
		CExpression *term = (*conjuncts)[i];
		if (COperator::EopScalarCmp != term->Pop()->Eopid())
			continue;
		const auto *used = term->DeriveUsedColumns();
		if (!used->FMember((*pdrgpcrInner)[0]) || used->IsDisjoint(outer))
			continue;
		if (selected < conjuncts->Size() && !CUtils::Equals((*conjuncts)[selected], term))
			return nullptr;
		selected = i;
	}
	if (selected == conjuncts->Size())
		return nullptr;

	// Extract the last matching comparison. Keep duplicates and residuals in order.
	CExpression *comparison = dslmatch::PexprTakeConjunct(conjuncts.Value(), selected);
	CExpression *inner = (*pexprSelect)[0];
	inner->AddRef();
	if (0 < conjuncts->Size())
		inner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			inner, CPredicateUtils::PexprConjunction(mp, conjuncts.Reset()));

	pexprApply->Pop()->AddRef();
	(*pexprApply)[0]->AddRef();
	return GPOS_NEW(mp) CExpression(mp, pexprApply->Pop(), (*pexprApply)[0],
		inner, comparison);
}

CExpression *
CDSLMatchView::PexprCorrelatedInnerJoinFilter(CMemoryPool *mp,
										  CExpression *pexprJoin,
										  BOOL fCompletePredicate)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pexprJoin);

	if (COperator::EopLogicalInnerJoin != pexprJoin->Pop()->Eopid() ||
		3 != pexprJoin->Arity())
	{
		return nullptr;
	}
	const BOOL fSubquery = (*pexprJoin)[2]->DeriveHasSubquery();
	if (fSubquery && !fCompletePredicate)
	{
		return CXformUtils::PexprSeparateSubqueryPreds(mp, pexprJoin);
	}
	if (!fSubquery && FLocalJoinPredicate(pexprJoin))
	{
		return nullptr;
	}

	// Typed patterns must retain the entire ON tree, including operand order.
	// Moving it to WHERE changes its evaluation site; require the shared
	// total/repeatable contract rather than silently using legacy splitting.
	if (fCompletePredicate &&
		!dslproperties::FQueryDemandInsensitive(pexprJoin))
	{
		return nullptr;
	}

	(*pexprJoin)[0]->AddRef();
	(*pexprJoin)[1]->AddRef();
	(*pexprJoin)[2]->AddRef();
	CExpression *pexprLocalJoin = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalInnerJoin(mp), (*pexprJoin)[0],
		(*pexprJoin)[1], CUtils::PexprScalarConstBool(mp, true));
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprLocalJoin,
		(*pexprJoin)[2]);
}

CExpression *
CDSLMatchView::PexprLiftedInput(CMemoryPool *mp, CExpression *carrier,
	const SJoinStep *path)
{
	CExpression *input = (*carrier)[0];
	input->AddRef();
	for (; path; path = path->outer)
		input = dsltree::PexprWithChild(mp, path->parent, path->side, input);
	return input;
}

// EOF
