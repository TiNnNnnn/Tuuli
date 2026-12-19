// Observable DSL rows retain ordinary columns and explicitly used system columns.
#ifndef GPOPT_CDSLColumnDomain_H
#define GPOPT_CDSLColumnDomain_H

#include "gpopt/base/CColRefSet.h"

namespace gpopt
{
class CDSLOp;
class CExpression;
class CDSLColumnDomain
{
public:
	// Consumes target and preserves the paths of its relational inputs.
	static CExpression *PexprRestoreJoinKeys(CMemoryPool *mp, CExpression *source, CExpression *target);
	// Parameters, when supplied from the source scope, belong to the left environment.
	static BOOL FJoinDependencies(
		CMemoryPool *mp, CExpression *pexprPred, CExpression *pexprLeft,
		CExpression *pexprRight, CColRefArray **ppdrgpcrLeft,
		CColRefArray **ppdrgpcrRight, const CColRefSet *parameters = nullptr);

	// Owned exact dependency partition for matching and target validation.
	static CColRefArray *PdrgpcrFilterDependencies(CMemoryPool *mp,
										   const CDSLOp *filter,
										   CExpression *predicate,
										   CExpression *child, ULONG symbol);

	// Owned domain of a bound relation or an explicit attribute/schema vector.
	static CColRefSet *PcrsBinding(CMemoryPool *mp, CRefCount *binding);
	// One output per grouping column, in first-occurrence order. Caller owns the array.
	static CColRefArray *PdrgpcrGroupingColumns(CMemoryPool *mp, CColRefArray *keys);
	static CColRefArray *PdrgpcrKey(CMemoryPool *mp, CExpression *relation);
	static BOOL FObservable(const CColRef *column);
	static CColRefArray *PdrgpcrOutput(CMemoryPool *mp, const CColRefSet *outputs);
};
}
#endif
