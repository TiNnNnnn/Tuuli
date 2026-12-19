#include "gpopt/xforms/CXformDSLRule_SetOp.h"

#include "gpopt/operators/CLogicalDifference.h"
#include "gpopt/operators/CLogicalDifferenceAll.h"
#include "gpopt/operators/CLogicalIntersect.h"
#include "gpopt/operators/CLogicalIntersectAll.h"
#include "gpopt/operators/CPatternMultiTree.h"

using namespace gpopt;

namespace
{
COperator *
PopSetOpPattern(CMemoryPool *mp, COperator::EOperatorId eopid)
{
	switch (eopid)
	{
		case COperator::EopLogicalIntersect:
			return GPOS_NEW(mp) CLogicalIntersect(mp);
		case COperator::EopLogicalIntersectAll:
			return GPOS_NEW(mp) CLogicalIntersectAll(mp);
		case COperator::EopLogicalDifference:
			return GPOS_NEW(mp) CLogicalDifference(mp);
		case COperator::EopLogicalDifferenceAll:
			return GPOS_NEW(mp) CLogicalDifferenceAll(mp);
		default:
			GPOS_ASSERT(!"unsupported DSL set-op root");
			return nullptr;
	}
}
}  // namespace

CXformDSLRule_SetOp::CXformDSLRule_SetOp(CMemoryPool *mp,
									 COperator::EOperatorId eopid,
									 EXformId exfid, const CHAR *szId)
	: CXformDSLRule(GPOS_NEW(mp) CExpression(
		  mp, PopSetOpPattern(mp, eopid),
		  GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternMultiTree(mp)))),
	  m_exfid(exfid),
	  m_szId(szId)
{
}
