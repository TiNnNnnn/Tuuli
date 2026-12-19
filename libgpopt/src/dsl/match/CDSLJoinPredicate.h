#ifndef GPOPT_CDSLJoinPredicate_H
#define GPOPT_CDSLJoinPredicate_H

#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLMatcher.h"

namespace gpopt::dslmatch
{
// Keep the exact dependency vectors alive until both children have matched.
struct SJoinPredicate
{
	CExpression *predicate;
	CColRefArray *left, *right;
	BOOL exact;

	SJoinPredicate(CMemoryPool *mp, CExpression *lhs, CExpression *rhs, CExpression *pred)
		: predicate(pred), exact(CDSLColumnDomain::FJoinDependencies(
			  mp, pred, lhs, rhs, &left, &right))
	{
	}
	SJoinPredicate(const SJoinPredicate &) = delete;
	SJoinPredicate &operator=(const SJoinPredicate &) = delete;
	~SJoinPredicate()
	{
		left->Release();
		right->Release();
	}

	BOOL FBind(const CDSLMatcher *matcher, CDSLModel *model,
			   const CDSLSymbolArray &symbols, ULONG offset) const
	{
		return matcher->FMatchPredicate(symbols[offset], predicate, model) &&
			model->FBind(symbols[offset + 1], left) && model->FBind(symbols[offset + 2], right);
	}
};
}  // namespace gpopt::dslmatch

#endif
