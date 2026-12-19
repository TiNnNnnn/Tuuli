#ifndef GPOPT_CXformDSLRule_Select_H
#define GPOPT_CXformDSLRule_Select_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_Select : public CXformDSLRule
{
public:
	explicit CXformDSLRule_Select(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleSelect; }
	const CHAR *SzId() const override { return "CXformDSLRule_Select"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_Select_H
