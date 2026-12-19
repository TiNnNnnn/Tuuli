#include "gpopt/xforms/CXformDSLRule_Select.h"

#include "gpopt/operators/CLogicalSelect.h"

using namespace gpopt;

CXformDSLRule_Select::CXformDSLRule_Select(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalSelect(mp), 2))
{
}
