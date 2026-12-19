#include "gpopt/xforms/CXformDSLRule_Exists.h"

#include "gpopt/operators/CPatternNode.h"

using namespace gpopt;

CXformDSLRule_Exists::CXformDSLRule_Exists(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CPatternNode(mp, CPatternNode::EmtMatchExistsApply), 3))
{
}
