#include "gpopt/xforms/CXformDSLRule_Agg.h"

#include "gpopt/operators/CPatternTree.h"

using namespace gpopt;

CXformDSLRule_Agg::CXformDSLRule_Agg(CMemoryPool *mp)
	: CXformDSLRule(GPOS_NEW(mp) CExpression(
		  mp, GPOS_NEW(mp) CPatternTree(mp)))
{
}
