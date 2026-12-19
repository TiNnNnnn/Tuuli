#include "gpopt/xforms/CXformDSLRule_Project.h"

#include "gpopt/operators/CLogicalProject.h"

using namespace gpopt;

CXformDSLRule_Project::CXformDSLRule_Project(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalProject(mp), 2))
{
}
