#include "gpopt/xforms/CXformDSLRule_CTEConsumer.h"

#include "gpopt/operators/CLogicalCTEConsumer.h"

using namespace gpopt;

CXformDSLRule_CTEConsumer::CXformDSLRule_CTEConsumer(CMemoryPool *mp)
	: CXformDSLRule(GPOS_NEW(mp) CExpression(
		  mp, GPOS_NEW(mp) CLogicalCTEConsumer(mp)))
{
}
