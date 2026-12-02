// Read-only traversal over relational operator templates.
#ifndef GPOPT_CDSLOpTraversal_H
#define GPOPT_CDSLOpTraversal_H

#include "gpopt/dsl/CDSLRule.h"

namespace gpopt::dslir
{
// Visit in preorder, left to right. Stop at the first matching node.
template <class Predicate>
BOOL
FAnyOp(const CDSLOp *root, const Predicate &matches)
{
	if (nullptr == root)
		return false;
	if (matches(*root))
		return true;
	for (ULONG i = 0; i < root->UlChildren(); ++i)
	{
		if (FAnyOp((*root)[i], matches))
			return true;
	}
	return false;
}
}  // namespace gpopt::dslir

#endif
