#include "gpopt/xforms/CXformDSLRule_InnerJoin.h"

#include "gpopt/operators/CLogicalInnerJoin.h"

using namespace gpopt;

CXformDSLRule_InnerJoin::CXformDSLRule_InnerJoin(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalInnerJoin(mp), 3))
{
}
