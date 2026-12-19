#include "gpopt/xforms/CXformDSLRule_MaxOneRow.h"

#include "gpopt/operators/CLogicalMaxOneRow.h"

using namespace gpopt;

CXformDSLRule_MaxOneRow::CXformDSLRule_MaxOneRow(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), 1))
{
}
