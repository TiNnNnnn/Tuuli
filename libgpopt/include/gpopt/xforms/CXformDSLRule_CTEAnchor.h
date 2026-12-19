#ifndef GPOPT_CXformDSLRule_CTEAnchor_H
#define GPOPT_CXformDSLRule_CTEAnchor_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_CTEAnchor : public CXformDSLRule
{
public:
	explicit CXformDSLRule_CTEAnchor(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleCTEAnchor; }
	const CHAR *SzId() const override { return "CXformDSLRule_CTEAnchor"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_CTEAnchor_H
