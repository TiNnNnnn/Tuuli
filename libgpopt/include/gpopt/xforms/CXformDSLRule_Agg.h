#ifndef GPOPT_CXformDSLRule_Agg_H
#define GPOPT_CXformDSLRule_Agg_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_Agg : public CXformDSLRule
{
public:
	explicit CXformDSLRule_Agg(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleAgg; }
	const CHAR *SzId() const override { return "CXformDSLRule_Agg"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_Agg_H
