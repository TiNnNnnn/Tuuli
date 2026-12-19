#ifndef GPOPT_CXformDSLRule_All_H
#define GPOPT_CXformDSLRule_All_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_All : public CXformDSLRule
{
public:
	explicit CXformDSLRule_All(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleAll; }
	const CHAR *SzId() const override { return "CXformDSLRule_All"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_All_H
