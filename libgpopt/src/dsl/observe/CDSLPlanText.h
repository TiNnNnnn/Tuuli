// Shared rendering for plan observations and matched template slices.
#ifndef GPOPT_CDSLPlanText_H
#define GPOPT_CDSLPlanText_H

#include <string>

#include "gpos/base.h"

namespace gpopt
{
class CDSLModel;
class CDSLOp;
class CDSLSymbol;

namespace dslplan
{
std::string Text(gpos::CMemoryPool *mp, const gpos::WCHAR *value);
std::string SymbolText(gpos::CMemoryPool *mp, const CDSLSymbol *symbol);
std::string TemplateBindings(const CDSLOp *source, const CDSLModel *model);
}
}
#endif
