#include "gpopt/xforms/CXformDSLRule_CTEAnchor.h"

#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/operators/CPatternLeaf.h"

using namespace gpopt;

CXformDSLRule_CTEAnchor::CXformDSLRule_CTEAnchor(CMemoryPool *mp)
	: CXformDSLRule(GPOS_NEW(mp) CExpression(
		  mp, GPOS_NEW(mp) CLogicalCTEAnchor(mp),
		  GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternLeaf(mp))))
{
}
