#ifndef GPOPT_CXformDSLRule_Project_H
#define GPOPT_CXformDSLRule_Project_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_Project : public CXformDSLRule
{
public:
	explicit CXformDSLRule_Project(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleProject; }
	const CHAR *SzId() const override { return "CXformDSLRule_Project"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_Project_H
