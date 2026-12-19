#ifndef GPOPT_CXformDSLRule_NotExists_H
#define GPOPT_CXformDSLRule_NotExists_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_NotExists : public CXformDSLRule
{
public:
	explicit CXformDSLRule_NotExists(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleNotExists; }
	const CHAR *SzId() const override { return "CXformDSLRule_NotExists"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_NotExists_H
