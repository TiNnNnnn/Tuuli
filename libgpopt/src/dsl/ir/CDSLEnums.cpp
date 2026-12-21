// Keep ORCA operator identities out of the portable rule compiler.
#include "gpopt/dsl/CDSLEnums.h"

#include <iterator>

using namespace gpopt;

namespace
{
struct SDispatch
{
	EDslOpKind kind;
	COperator::EOperatorId regular;
	COperator::EOperatorId distinct = regular;
};

constexpr SDispatch dispatch[] = {
	{EdslopInput, COperator::EopSentinel},
	{EdslopInnerJoin, COperator::EopLogicalInnerJoin},
	{EdslopLeftJoin, COperator::EopLogicalLeftOuterJoin},
	{EdslopFilter, COperator::EopLogicalSelect},
	{EdslopInSubFilter, COperator::EopLogicalLeftSemiApplyIn},
	{EdslopExists, COperator::EopLogicalLeftSemiApply},
	{EdslopNotExists, COperator::EopLogicalLeftAntiSemiApply},
	{EdslopProj, COperator::EopLogicalProject, COperator::EopLogicalGbAgg},
	{EdslopAgg, COperator::EopLogicalGbAgg},
	{EdslopSort, COperator::EopLogicalLimit},
	{EdslopLimit, COperator::EopLogicalLimit},
	{EdslopUnion, COperator::EopLogicalUnionAll, COperator::EopLogicalUnion},
	{EdslopCompute, COperator::EopLogicalProject},
	{EdslopAny, COperator::EopLogicalLeftSemiApplyIn},
	{EdslopAll, COperator::EopLogicalLeftAntiSemiApplyNotIn},
	{EdslopEmpty, COperator::EopLogicalConstTableGet},
	{EdslopSemiJoin, COperator::EopLogicalLeftSemiJoin},
	{EdslopSemiApply, COperator::EopLogicalLeftSemiApply},
	{EdslopAntiJoin, COperator::EopLogicalLeftAntiSemiJoin},
	{EdslopAntiApply, COperator::EopLogicalLeftAntiSemiApply},
	{EdslopInnerApply, COperator::EopLogicalInnerApply},
	{EdslopLeftOuterApply, COperator::EopLogicalLeftOuterApply},
	{EdslopAntiJoinNotIn, COperator::EopLogicalLeftAntiSemiJoinNotIn},
	{EdslopAntiApplyNotIn, COperator::EopLogicalLeftAntiSemiApplyNotIn},
	{EdslopWindowRows, COperator::EopLogicalSequenceProject},
	{EdslopWindowFrame, COperator::EopLogicalSequenceProject},
	{EdslopMaxOneRow, COperator::EopLogicalMaxOneRow},
	{EdslopAssertMaxOneRow, COperator::EopLogicalAssert},
	{EdslopIntersect, COperator::EopLogicalIntersectAll, COperator::EopLogicalIntersect},
	{EdslopExcept, COperator::EopLogicalDifferenceAll, COperator::EopLogicalDifference},
	{EdslopRowNumber, COperator::EopLogicalSequenceProject},
	{EdslopFullJoin, COperator::EopLogicalFullOuterJoin},
	{EdslopCTEConsumer, COperator::EopLogicalCTEConsumer},
	{EdslopCTEAnchor, COperator::EopLogicalCTEAnchor},
	{EdslopBind, COperator::EopSentinel},
	{EdslopProjectSet, COperator::EopLogicalProject},
};

static_assert(std::size(dispatch) == EdslopSentinel);
static_assert([] {
	for (ULONG i = 0; i < std::size(dispatch); ++i)
		if (dispatch[i].kind != i) return false;
	return true;
}(), "Each DSL operator needs an explicit ORCA dispatch entry");
}  // namespace

COperator::EOperatorId
CDSLOpKindTable::Eopid(EDslOpKind edslop, BOOL fDistinct)
{
	if (static_cast<ULONG>(edslop) >= std::size(dispatch)) return COperator::EopSentinel;
	const auto &entry = dispatch[edslop];
	return fDistinct ? entry.distinct : entry.regular;
}

BOOL
CDSLOpKindTable::FHasPreUnnestRepresentation(EDslOpKind edslop)
{
	return EdslopExists == edslop || EdslopNotExists == edslop ||
		   EdslopInSubFilter == edslop || EdslopAny == edslop ||
		   EdslopAll == edslop;
}

BOOL
CDSLOpKindTable::FSourceRootDispatchSupported(EDslOpKind edslop,
										   BOOL fDistinct)
{
	return EdslopInput != edslop && FMatcherSupported(edslop) &&
		   COperator::EopSentinel != Eopid(edslop, fDistinct);
}
