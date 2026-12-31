// Shared native expression properties. No rule bindings or scheduling state.
#ifndef GPOPT_CDSLExpressionProperties_H
#define GPOPT_CDSLExpressionProperties_H

#include "gpos/base.h"
#include "gpopt/base/CMaxCard.h"
#include "gpopt/base/CColRef.h"

namespace gpopt
{
class CExpression;
class CColRefSet;

namespace dslproperties
{
// Returns owned determinant columns for a complete grouping FD.
CColRefArray *PdrgpcrMinimalGrouping(gpos::CMemoryPool *mp, CExpression *group,
	const CColRefArray *keys);
BOOL FCanDiscardGroupingKeys(gpos::CMemoryPool *mp, CExpression *group,
	const CColRefArray *retained, CExpression *project = nullptr);
BOOL FOperatorOid(gpmd::IMDId *mdid, OID oid);
BOOL FMixedWidthIntegerComparison(gpmd::IMDId *comparison);
OID GroupingComparisonDomain(const gpmd::IMDType *type);
BOOL FBytewiseJsonbGrouping(const gpmd::IMDType *type);
BOOL FGroupingIdentifiesInputRow(gpos::CMemoryPool *mp, CExpression *input, const CColRefArray *grouping);
BOOL FScalarSubplanMayReturnMany(gpos::CMemoryPool *mp, CExpression *input);
BOOL FAtMostOneDistinctGroup(gpos::CMemoryPool *mp, CExpression *input);
BOOL FGroupingKeysSafeForRewrite(gpos::CMemoryPool *mp, CExpression *group);
// Inputs are borrowed. Unknown operators are not evidence of error freedom.
// aggregateInput must belong to the aggregate's actual relational input.
BOOL FScalarTreeProvablyErrorFree(CExpression *pexpr,
	const CMaxCard &aggregateInput = CMaxCard());
BOOL FAggregateTreeProvablyErrorFree(CExpression *pexpr, CExpression *inputBound);
BOOL FScalarTreeProvablyDeterministic(CExpression *pexpr);
BOOL FDirectEqualityErrorFree(const CColRefArray *left, const CColRefArray *right);
// observableOnly applies to this output boundary, never to its inputs.
BOOL FRelationalTreeProvablyErrorFree(CExpression *pexpr,
	BOOL deterministic = false, BOOL observableOnly = false);
// A deferred SubPlan output is an evaluation, not an ordinary stored column.
BOOL FDeferredColumnsProvablySafe(CExpression *source, const CColRefSet *used,
	BOOL deterministic, BOOL allowQuantified = false);

// Sufficient evidence that early termination and full evaluation agree.
// Also accepts scalar operands using the same totality/repeatability checks.
BOOL FQueryDemandInsensitive(CExpression *pexpr);
// Only row counts are observed. Keep all expressions, including projected items.
BOOL FCardinalityInputProvablySafe(CExpression *expr, BOOL deterministic);
BOOL FExistenceInputProvablySafe(CExpression *expr, BOOL deterministic = false);
BOOL FProjectSetCollapseSafe(CExpression *upper, CExpression *lower);
BOOL FSetInputsDemandInsensitive(gpos::CMemoryPool *mp, CExpression *setop);
BOOL FCanNarrowDistinctUnion(gpos::CMemoryPool *mp, CExpression *setop,
	const CColRefArray *output);
// Structural upper bound for COUNT and ROW_NUMBER. Unknown or overflowing sums return ullong_max.
ULLONG UllRowBound(CExpression *input);
BOOL FRankBounded(CExpression *input, const CColRefArray *partition);
BOOL FWindowSpecProvablyErrorFree(CExpression *expr);
// A fixed natural-number slice bound, allowing only audited total casts.
BOOL FNonnegativeLimitBound(CExpression *expr, LINT *bound = nullptr);

// Conservative frame footprint for the supported native lowering. Unlike
// DeriveUsedColumns, retains reads owned by nested relational scopes. Caller
// owns the result; nullptr means unknown, never an empty footprint. This is
// structural evidence only, not source admissibility or receipt authorization.
CColRefSet *PcrsFrameReads(gpos::CMemoryPool *mp, CExpression *pexpr);

// Follow only relational edges that cannot introduce NULL for this column.
BOOL FExpressionProvesNotNull(gpos::CMemoryPool *mp, CExpression *pexpr,
	const CColRef *pcr);
}  // namespace dslproperties
}  // namespace gpopt

#endif  // !GPOPT_CDSLExpressionProperties_H
