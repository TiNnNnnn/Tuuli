#include "gpopt/xforms/CXformDSLRule_InSub.h"

#include "gpopt/operators/CPatternNode.h"

using namespace gpopt;

CXformDSLRule_InSub::CXformDSLRule_InSub(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp)
			  CPatternNode(mp, CPatternNode::EmtMatchInSubApplyOrSemiJoin), 3))
{
}
