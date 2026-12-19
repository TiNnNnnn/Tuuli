// Observable DSL rows retain ordinary columns and explicitly used system columns.
#ifndef GPOPT_CDSLColumnDomain_H
#define GPOPT_CDSLColumnDomain_H

#include "gpopt/base/CColRefSet.h"
#include "gpos/common/CAutoRef.h"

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
	// Emit in input order. Validation can stop on the first mismatched column.
	template <class Emit>
	static BOOL
	FVisitUnion(CMemoryPool *mp, const CColRefArray *left, const CColRefArray *right,
				const Emit &emit)
	{
		CAutoRef<CBitSet> seen(GPOS_NEW(mp) CBitSet(mp));
		for (const auto *input : {left, right})
		{
			for (ULONG i = 0; i < input->Size(); ++i)
			{
				CColRef *column = (*input)[i];
				if (!seen->ExchangeSet(column->Id()) && !emit(column))
					return false;
			}
		}
		return true;
	}

	// Intersection retains repeated columns from the input vector.
	template <class Emit>
	static BOOL
	FVisitIntersect(const CColRefArray *input, const CColRefSet *domain, const Emit &emit)
	{
		for (ULONG i = 0; i < input->Size(); ++i)
		{
			CColRef *column = (*input)[i];
			if (domain->FMember(column) && !emit(column))
				return false;
		}
		return true;
	}

	// One output per grouping column, in first-occurrence order. Caller owns the array.
	static CColRefArray *PdrgpcrGroupingColumns(CMemoryPool *mp, CColRefArray *keys);
	static CColRefArray *PdrgpcrKey(CMemoryPool *mp, CExpression *relation);
	static BOOL FObservable(const CColRef *column);
	static CColRefArray *PdrgpcrOutput(CMemoryPool *mp, const CColRefSet *outputs);
};
}
#endif
