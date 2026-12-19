#include "gpopt/xforms/CXformDSLRule_LeftJoin.h"

#include "gpopt/operators/CLogicalLeftOuterJoin.h"

using namespace gpopt;

CXformDSLRule_LeftJoin::CXformDSLRule_LeftJoin(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalLeftOuterJoin(mp), 3))
{
}
