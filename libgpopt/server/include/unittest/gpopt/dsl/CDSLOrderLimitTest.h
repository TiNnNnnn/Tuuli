#ifndef GPOPT_CDSLOrderLimitTest_H
#define GPOPT_CDSLOrderLimitTest_H

#include "gpos/base.h"

namespace gpopt
{
using namespace gpos;

class CDSLOrderLimitTest
{
public:
	static GPOS_RESULT EresUnittest();
	static GPOS_RESULT EresUnittest_FusedLimitSortRoundTrip();
	static GPOS_RESULT EresUnittest_PlanTemplateSlice();
	static GPOS_RESULT EresUnittest_SortOverLimitStaysNested();
	static GPOS_RESULT EresUnittest_PlainLimitRejectsHiddenOrder();
	static GPOS_RESULT EresUnittest_OffsetOnlyLimitRoundTrip();
	static GPOS_RESULT EresUnittest_SliceObservationContracts();
	static GPOS_RESULT EresUnittest_ExactOrderSpecRoundTrip();
	static GPOS_RESULT EresUnittest_TargetScalarConstants();
	static GPOS_RESULT EresUnittest_WindowRowsRoundTrip();
	static GPOS_RESULT EresUnittest_WindowFilterBindings();
	static GPOS_RESULT EresUnittest_WindowContextBindings();
	static GPOS_RESULT EresUnittest_WindowDeferredBinding();
	static GPOS_RESULT EresUnittest_RowNumberConstructiveTarget();
	static GPOS_RESULT EresUnittest_MaxOneRowReplacement();
	static GPOS_RESULT EresUnittest_ScalarCardinalityDecorrelation();
};
}  // namespace gpopt

#endif  // !GPOPT_CDSLOrderLimitTest_H
