#ifndef GPOPT_CDSLConjuncts_H
#define GPOPT_CDSLConjuncts_H

#include "gpos/task/IWorker.h"
#include "gpopt/operators/CPredicateUtils.h"

namespace gpopt::dslmatch
{
// Same left-to-right AND traversal as CollectConjuncts, without retaining leaves.
template <class Test>
BOOL
FAnyConjunct(CExpression *expr, const Test &test)
{
	GPOS_CHECK_STACK_SIZE;
	if (!CPredicateUtils::FAnd(expr))
		return test(expr);
	for (ULONG i = 0; i < expr->Arity(); ++i)
		if (FAnyConjunct((*expr)[i], test))
			return true;
	return false;
}
}  // namespace gpopt::dslmatch

#endif
