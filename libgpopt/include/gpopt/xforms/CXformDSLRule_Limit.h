#ifndef GPOPT_CXformDSLRule_Limit_H
#define GPOPT_CXformDSLRule_Limit_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_Limit : public CXformDSLRule
{
public:
	explicit CXformDSLRule_Limit(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleLimit; }
	const CHAR *SzId() const override { return "CXformDSLRule_Limit"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_Limit_H
