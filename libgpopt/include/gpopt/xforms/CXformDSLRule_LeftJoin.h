#ifndef GPOPT_CXformDSLRule_LeftJoin_H
#define GPOPT_CXformDSLRule_LeftJoin_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_LeftJoin : public CXformDSLRule
{
public:
	explicit CXformDSLRule_LeftJoin(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleLeftJoin; }
	const CHAR *SzId() const override { return "CXformDSLRule_LeftJoin"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_LeftJoin_H
