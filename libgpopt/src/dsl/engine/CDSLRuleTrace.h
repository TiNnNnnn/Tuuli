// Rule outcome events shared with the CBO adapter. Stage numbers are trace data.
#ifndef GPOPT_CDSLRuleTrace_H
#define GPOPT_CDSLRuleTrace_H

#include "gpopt/dsl/CDSLRewriteDecision.h"

namespace gpopt
{
enum EDslTraceStage
{
	EdsltraceMatchRejected = 0,
	EdsltraceConstraintRejected,
	EdsltraceInstantiateRejected,
	EdsltraceApplied,
	EdsltraceDuplicate,
	EdsltraceBudgetExhausted,
	EdsltraceBudgetSkipped
};

void
TraceDSLRule(CMemoryPool *mp, ULONG ulRuleId, EDslTraceStage edsltrace,
			 const CDSLRule *prule, const CExpression *pexprSrc,
			 const CDSLRewriteDecision *decision = nullptr);
}  // namespace gpopt

#endif
