#ifndef GPOPT_CXformDSLRule_MaxOneRow_H
#define GPOPT_CXformDSLRule_MaxOneRow_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_MaxOneRow : public CXformDSLRule
{
public:
	explicit CXformDSLRule_MaxOneRow(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleMaxOneRow; }
	const CHAR *SzId() const override { return "CXformDSLRule_MaxOneRow"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_MaxOneRow_H
