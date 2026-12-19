#include "gpopt/xforms/CXformDSLRule_Limit.h"

#include "gpopt/operators/CLogicalLimit.h"

using namespace gpopt;

CXformDSLRule_Limit::CXformDSLRule_Limit(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalLimit(mp), 3))
{
}
