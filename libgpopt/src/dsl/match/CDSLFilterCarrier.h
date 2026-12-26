// Native Filter representations shared by both DSL versions.
#ifndef GPOPT_CDSLFilterCarrier_H
#define GPOPT_CDSLFilterCarrier_H

#include "gpopt/dsl/CDSLMatcher.h"

namespace gpopt::dslfilter
{
constexpr ULONG MaxFilterChain = 16;

inline BOOL
FSubqueryCarrier(COperator::EOperatorId op)
{
	return COperator::EopLogicalLeftSemiApplyIn == op || COperator::EopLogicalLeftSemiJoin == op;
}

const CDSLOp *PopCollectChain(const CDSLOp *root, const CDSLOp **filters, ULONG capacity, ULONG *count);
const CDSLOp *PopCarrierBase(const CDSLOp *filter, COperator::EOperatorId carrier);
BOOL FDirectEquality(const CDSLRule *rule, EDslConstraintKind kind, const CDSLSymbol *first, const CDSLSymbol *second);

class CDSLFilterCarrier
{
	CMemoryPool *m_mp;
	const CDSLMatcher *m_pmatcher;
	const CDSLRule *m_prule;

	BOOL FMatchPushedDownInnerJoin(const CDSLOp *root, CExpression *join, CDSLModel *model) const;
	BOOL FMatchSubqueryCarrier(const CDSLOp *root, CExpression *expr, CDSLModel *model) const;

public:
	CDSLFilterCarrier(CMemoryPool *mp, const CDSLMatcher *matcher)
		: m_mp(mp), m_pmatcher(matcher), m_prule(matcher->Prule())
	{
	}
	BOOL FMatch(const CDSLOp *root, CExpression *expr, CDSLModel *model) const;
};
}

#endif
