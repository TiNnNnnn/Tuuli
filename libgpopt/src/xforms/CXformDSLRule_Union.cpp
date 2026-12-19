#include "gpopt/xforms/CXformDSLRule_Union.h"

#include "gpopt/operators/CLogicalUnion.h"
#include "gpopt/operators/CPatternMultiTree.h"

using namespace gpopt;

CXformDSLRule_Union::CXformDSLRule_Union(CMemoryPool *mp)
	: CXformDSLRule(GPOS_NEW(mp) CExpression(
		  mp, GPOS_NEW(mp) CLogicalUnion(mp),
		  GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternMultiTree(mp))))
{
}
