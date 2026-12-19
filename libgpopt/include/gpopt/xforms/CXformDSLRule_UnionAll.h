#ifndef GPOPT_CXformDSLRule_UnionAll_H
#define GPOPT_CXformDSLRule_UnionAll_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_UnionAll : public CXformDSLRule
{
public:
	explicit CXformDSLRule_UnionAll(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleUnionAll; }
	const CHAR *SzId() const override { return "CXformDSLRule_UnionAll"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_UnionAll_H
