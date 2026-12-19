#ifndef GPOPT_CXformDSLRule_Exists_H
#define GPOPT_CXformDSLRule_Exists_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_Exists : public CXformDSLRule
{
public:
	explicit CXformDSLRule_Exists(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleExists; }
	const CHAR *SzId() const override { return "CXformDSLRule_Exists"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_Exists_H
