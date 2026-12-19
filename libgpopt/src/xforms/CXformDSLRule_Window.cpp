#include "gpopt/xforms/CXformDSLRule_Window.h"

#include "gpopt/operators/CLogicalSequenceProject.h"

using namespace gpopt;

CXformDSLRule_Window::CXformDSLRule_Window(CMemoryPool *mp)
	: CXformDSLRule(PexprWithTreeChildren(
		  mp, GPOS_NEW(mp) CLogicalSequenceProject(mp), 2))
{
}
