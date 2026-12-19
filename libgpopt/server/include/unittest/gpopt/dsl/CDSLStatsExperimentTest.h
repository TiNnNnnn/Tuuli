//---------------------------------------------------------------------------
// Cardinality experiment tests.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLStatsExperimentTest_H
#define GPOPT_CDSLStatsExperimentTest_H

#include "gpos/base.h"

namespace gpopt
{
using namespace gpos;

class CDSLStatsExperimentTest
{
public:
	static GPOS_RESULT EresUnittest();
	static GPOS_RESULT EresUnittest_ResolveSPJBoundaries();
	static GPOS_RESULT EresUnittest_ExpressionFingerprintRoundTrip();
	static GPOS_RESULT EresUnittest_StrictInput();
	static GPOS_RESULT EresUnittest_InputContextDoesNotDeriveStats();
	static GPOS_RESULT EresUnittest_ConstantInputContext();
	static GPOS_RESULT EresUnittest_SetOpInputContext();
	static GPOS_RESULT EresUnittest_CachedLogicalContext();
	static GPOS_RESULT EresUnittest_ShapesAndBindings();
	static GPOS_RESULT EresUnittest_PlanTemplateContext();
	static GPOS_RESULT EresUnittest_SubquerySlices();
	static GPOS_RESULT EresUnittest_PlanTemplateSymbols();
	static GPOS_RESULT EresUnittest_PlanTemplateLeafLayout();
	static GPOS_RESULT EresUnittest_PlanTemplateSharedInputs();
	static GPOS_RESULT EresUnittest_RouteTemplateContext();
	static GPOS_RESULT EresUnittest_PlanTemplateExpressions();
	static GPOS_RESULT EresUnittest_WindowMetadata();
	static GPOS_RESULT EresUnittest_RehashAlreadyEquivalentGroups();
};
}  // namespace gpopt

#endif
