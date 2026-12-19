#include "gpopt/xforms/CXformDSLRule_NotExists.h"

#include "gpopt/operators/CPatternNode.h"

using namespace gpopt;

CXformDSLRule_NotExists::CXformDSLRule_NotExists(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp)
			  CPatternNode(mp, CPatternNode::EmtMatchNotExistsApplyOrAntiSemiJoin), 3))
{
}
