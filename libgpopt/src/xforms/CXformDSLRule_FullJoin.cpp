#include "gpopt/xforms/CXformDSLRule_FullJoin.h"

#include "gpopt/operators/CLogicalFullOuterJoin.h"

using namespace gpopt;

CXformDSLRule_FullJoin::CXformDSLRule_FullJoin(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalFullOuterJoin(mp), 3))
{
}
