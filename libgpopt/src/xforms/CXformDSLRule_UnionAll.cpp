#include "gpopt/xforms/CXformDSLRule_UnionAll.h"

#include "gpopt/operators/CLogicalUnionAll.h"
#include "gpopt/operators/CPatternMultiTree.h"

using namespace gpopt;

CXformDSLRule_UnionAll::CXformDSLRule_UnionAll(CMemoryPool *mp)
	: CXformDSLRule(GPOS_NEW(mp) CExpression(
		  mp, GPOS_NEW(mp) CLogicalUnionAll(mp),
		  GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternMultiTree(mp))))
{
}
