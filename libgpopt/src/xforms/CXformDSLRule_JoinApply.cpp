#include "gpopt/xforms/CXformDSLRule_JoinApply.h"

#include "gpopt/operators/CPatternNode.h"

using namespace gpopt;

CXformDSLRule_JoinApply::CXformDSLRule_JoinApply(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CPatternNode(mp, CPatternNode::EmtMatchJoinApply), 3))
{
}
