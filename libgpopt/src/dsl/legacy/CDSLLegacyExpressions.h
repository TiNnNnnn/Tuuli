#pragma once

#include "gpopt/dsl/CDSLRule.h"

namespace gpopt
{
class CDSLModel;
class CDSLInstantiator;

namespace dsllegacy
{
const char *SzExpressionError(EDslConstraintKind kind, const CDSLSymbolArray *ports);
BOOL FCheckExpression(CMemoryPool *mp, const CDSLRule *rule, const CDSLConstraint *constraint,
                      CDSLModel *model, CDSLInstantiator &materializer);
}
}  // namespace gpopt
