#ifndef GPOPT_CXformDSLRule_JoinApply_H
#define GPOPT_CXformDSLRule_JoinApply_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_JoinApply : public CXformDSLRule
{
public:
	explicit CXformDSLRule_JoinApply(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleJoinApply; }
	const CHAR *SzId() const override { return "CXformDSLRule_JoinApply"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_JoinApply_H
