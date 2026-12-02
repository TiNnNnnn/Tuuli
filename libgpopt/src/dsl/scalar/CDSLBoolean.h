// Shared construction of native Boolean expressions from DSL operands.
#ifndef GPOPT_CDSLBoolean_H
#define GPOPT_CDSLBoolean_H

#include "gpopt/operators/CExpression.h"

namespace gpopt::dslscalar
{
// Consumes both references, including when the result is one operand.
CExpression *
PexprBooleanConnective(CMemoryPool *mp, CExpression *left, CExpression *right,
	BOOL conjunction);

// Consumes the operand reference.
CExpression *
PexprBuildNegation(CMemoryPool *mp, CExpression *input, BOOL fNotTrue);
}  // namespace gpopt::dslscalar

#endif
