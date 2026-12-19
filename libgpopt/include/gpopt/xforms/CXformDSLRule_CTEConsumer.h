#ifndef GPOPT_CXformDSLRule_CTEConsumer_H
#define GPOPT_CXformDSLRule_CTEConsumer_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_CTEConsumer : public CXformDSLRule
{
public:
	explicit CXformDSLRule_CTEConsumer(CMemoryPool *mp);

	EXformId Exfid() const override { return ExfDSLRuleCTEConsumer; }
	const CHAR *SzId() const override { return "CXformDSLRule_CTEConsumer"; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_CTEConsumer_H
