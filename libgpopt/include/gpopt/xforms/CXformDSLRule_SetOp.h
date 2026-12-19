#ifndef GPOPT_CXformDSLRule_SetOp_H
#define GPOPT_CXformDSLRule_SetOp_H

#include "gpopt/xforms/CXformDSLRule.h"

namespace gpopt
{
class CXformDSLRule_SetOp : public CXformDSLRule
{
	const EXformId m_exfid;
	const CHAR *m_szId;

public:
	CXformDSLRule_SetOp(CMemoryPool *mp, COperator::EOperatorId eopid,
						 EXformId exfid, const CHAR *szId);

	EXformId Exfid() const override { return m_exfid; }
	const CHAR *SzId() const override { return m_szId; }
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_SetOp_H
