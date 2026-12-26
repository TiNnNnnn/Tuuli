// Join and Apply source patterns share the generic matcher for both relational children.
#ifndef GPOPT_CDSLJoinMatcher_H
#define GPOPT_CDSLJoinMatcher_H

#include "gpos/base.h"

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

class CDSLMatcher;

class CDSLJoinMatcher
{
	CMemoryPool *m_mp;
	const CDSLMatcher *m_pmatcher;
	const CDSLRule *m_prule;

	BOOL FMatchOn(const CDSLOp *pattern, CExpression *join, CDSLModel *model) const;
	BOOL FMatchQualifiedNotIn(const CDSLOp *pattern, CExpression *join, CDSLModel *model) const;
	BOOL FMatchKeys(const CDSLOp *pattern, CExpression *join, CDSLModel *model) const;

public:
	CDSLJoinMatcher(const CDSLJoinMatcher &) = delete;

	CDSLJoinMatcher(CMemoryPool *mp, const CDSLMatcher *pmatcher,
				   const CDSLRule *prule)
		: m_mp(mp), m_pmatcher(pmatcher), m_prule(prule)
	{
		GPOS_ASSERT(nullptr != mp);
		GPOS_ASSERT(nullptr != pmatcher);
	}

	static BOOL FApplyAlias(COperator::EOperatorId expected, COperator::EOperatorId actual);

	BOOL FMatch(const CDSLOp *popJoin, CExpression *pexprJoin,
				CDSLModel *pmodel) const;
};
}  // namespace gpopt

#endif	// !GPOPT_CDSLJoinMatcher_H
