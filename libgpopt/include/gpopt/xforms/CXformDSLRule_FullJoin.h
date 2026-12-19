#ifndef GPOPT_CXformDSLRule_FullJoin_H
#define GPOPT_CXformDSLRule_FullJoin_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_FullJoin : public CXformDSLRule
{
public:
	explicit CXformDSLRule_FullJoin(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleFullJoin; }
	const CHAR *SzId() const override { return "CXformDSLRule_FullJoin"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_FullJoin_H
