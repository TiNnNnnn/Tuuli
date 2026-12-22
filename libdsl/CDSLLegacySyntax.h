// WeTune spellings accepted by the DSL reader.
#ifndef GPOPT_CDSLLegacySyntax_H
#define GPOPT_CDSLLegacySyntax_H

#include "CDSLRuleKinds.h"

namespace gpopt::dsllegacy
{
bool FConstraint(const char *name, EDslConstraintKind kind);
bool FExpressionDefinition(EDslConstraintKind kind);
EDslOpKind EdslopAlias(const char *name);
}

#endif
