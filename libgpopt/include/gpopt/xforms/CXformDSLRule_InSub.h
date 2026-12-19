#ifndef GPOPT_CXformDSLRule_InSub_H
#define GPOPT_CXformDSLRule_InSub_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_InSub : public CXformDSLRule
{
public:
	explicit CXformDSLRule_InSub(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleInSub; }
	const CHAR *SzId() const override { return "CXformDSLRule_InSub"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_InSub_H
