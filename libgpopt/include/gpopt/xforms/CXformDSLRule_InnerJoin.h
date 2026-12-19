#ifndef GPOPT_CXformDSLRule_InnerJoin_H
#define GPOPT_CXformDSLRule_InnerJoin_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_InnerJoin : public CXformDSLRule
{
public:
	explicit CXformDSLRule_InnerJoin(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleInnerJoin; }
	const CHAR *SzId() const override { return "CXformDSLRule_InnerJoin"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_InnerJoin_H
