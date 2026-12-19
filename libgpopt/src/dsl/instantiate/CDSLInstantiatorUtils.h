// Shared helpers private to the instantiator implementation.
// Not part of the installed DSL API. No state or duplicate implementations.
#ifndef GPOPT_CDSLInstantiatorUtils_H
#define GPOPT_CDSLInstantiatorUtils_H

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/base/CColRefSet.h"

namespace gpopt
{
namespace dslinstantiator
{
CColRefArray *
PdrgpcrLiveOutput(CMemoryPool *mp, CExpression *pexpr);

BOOL
FColSetContainsArray(const CColRefSet *pcrs,
					 const CColRefArray *pdrgpcr);

BOOL
FSameGlobalDedup(CMemoryPool *mp, CExpression *expression, CColRefArray *grouping);

inline BOOL
FSameColumnType(const CColRef *from, const CColRef *to)
{
	return from == to || (from->RetrieveType()->MDId()->Equals(to->RetrieveType()->MDId()) &&
		from->TypeModifier() == to->TypeModifier());
}

// Rebind consumes child. Restore borrows child and the captured aggregate shell.
CExpression *
PexprRebindProject(CMemoryPool *mp, CExpression *child, const CColRefArray *source,
	const CColRefArray *target, CExpression *list);

CExpression *
PexprRestoreProject(CMemoryPool *mp, CExpression *shell, CExpression *child,
	const CColRefArray *source, const CColRefArray *target);

// Consume child and list; remove only self-aliases already supplied by child.
CExpression *
PexprProjectWithoutSelfAliases(CMemoryPool *mp, CExpression *child,
	CExpression *list);

CExpression *
PexprRemapPredicate(CMemoryPool *mp, CExpression *pexpr,
				   UlongToColRefMap *mapping);

CExpression *
PexprRebuildComparisons(CMemoryPool *mp, CExpression *pexpr);

const CDSLOp *
PopOnlyBoundInSub(const CDSLOp *pop, const CDSLModel *pmodel,
				  ULONG *pulMatches);
}  // namespace dslinstantiator
}  // namespace gpopt

#endif
