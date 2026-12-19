#ifndef GPOPT_CXformDSLRule_Union_H
#define GPOPT_CXformDSLRule_Union_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_Union : public CXformDSLRule
{
public:
	explicit CXformDSLRule_Union(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleUnion; }
	const CHAR *SzId() const override { return "CXformDSLRule_Union"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_Union_H
