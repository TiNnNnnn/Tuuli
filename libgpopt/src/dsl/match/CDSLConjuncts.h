#ifndef GPOPT_CDSLConjuncts_H
#define GPOPT_CDSLConjuncts_H

#include "gpos/task/IWorker.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CPredicateUtils.h"

namespace gpopt::dslmatch
{
// Same left-to-right AND traversal as CollectConjuncts, without retaining leaves.
template <class Test>
BOOL
FVisitConjuncts(CExpression *expr, const Test &test)
{
	GPOS_CHECK_STACK_SIZE;
	if (!CPredicateUtils::FAnd(expr))
		return test(expr);
	for (ULONG i = 0; i < expr->Arity(); ++i)
		if (!FVisitConjuncts((*expr)[i], test))
			return false;
	return true;
}

template <class Test>
BOOL
FAnyConjunct(CExpression *expr, const Test &test)
{
	return !FVisitConjuncts(expr, [&](CExpression *leaf) { return !test(leaf); });
}

// Transfer one occurrence, preserving the order of all unselected siblings.
inline CExpression *
PexprTakeConjunct(CExpressionArray *terms, ULONG index)
{
	for (ULONG i = index + 1; i < terms->Size(); ++i)
		terms->Swap(i - 1, i);
	return terms->RemoveLast();
}

template <class Test>
CExpression *
PexprTakeFirst(CExpressionArray *terms, const Test &test)
{
	for (ULONG i = 0; i < terms->Size(); ++i)
		if (test((*terms)[i]))
			return PexprTakeConjunct(terms, i);
	return nullptr;
}

// Consume the remaining terms. A lone quantifier leaves the input unchanged.
inline CExpression *
PexprResidualInput(CMemoryPool *mp, CExpression *input, CExpressionArray *terms)
{
	input->AddRef();
	if (!terms->Size())
	{
		terms->Release();
		return input;
	}
	return CUtils::PexprSafeSelect(mp, input, CPredicateUtils::PexprConjunction(mp, terms));
}
}  // namespace gpopt::dslmatch

#endif
