#ifndef GPOPT_CXformDSLRule_Window_H
#define GPOPT_CXformDSLRule_Window_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_Window : public CXformDSLRule
{
public:
	explicit CXformDSLRule_Window(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleWindow; }
	const CHAR *SzId() const override { return "CXformDSLRule_Window"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_Window_H
