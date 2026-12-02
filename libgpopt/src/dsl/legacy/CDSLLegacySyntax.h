// WeTune spellings accepted by the DSL reader.
#ifndef GPOPT_CDSLLegacySyntax_H
#define GPOPT_CDSLLegacySyntax_H

#include "gpopt/dsl/CDSLEnums.h"

namespace gpopt::dsllegacy
{
BOOL FConstraint(const CHAR *name, EDslConstraintKind kind);
EDslOpKind EdslopAlias(const CHAR *name);
}

#endif
