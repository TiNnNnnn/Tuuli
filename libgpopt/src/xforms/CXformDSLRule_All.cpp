#include "gpopt/xforms/CXformDSLRule_All.h"

#include "gpopt/operators/CPatternNode.h"

using namespace gpopt;

CXformDSLRule_All::CXformDSLRule_All(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CPatternNode(mp, CPatternNode::EmtMatchAllApply), 3))
{
}
