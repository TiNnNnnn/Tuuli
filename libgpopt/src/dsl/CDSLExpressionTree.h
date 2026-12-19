#ifndef GPOPT_CDSLExpressionTree_H
#define GPOPT_CDSLExpressionTree_H

#include "gpopt/operators/CExpression.h"

namespace gpopt::dsltree
{
// Borrow the parent, transfer the replacement, share the untouched siblings.
inline CExpression *
PexprWithChild(CMemoryPool *mp, CExpression *parent, ULONG side,
	CExpression *replacement)
{
	GPOS_ASSERT(side < parent->Arity());
	CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp, parent->Arity());
	for (ULONG i = 0; i < parent->Arity(); ++i)
	{
		if (i != side)
			(*parent)[i]->AddRef();
		children->Append(i == side ? replacement : (*parent)[i]);
	}
	parent->Pop()->AddRef();
	return GPOS_NEW(mp) CExpression(mp, parent->Pop(), children);
}
}  // namespace gpopt::dsltree

#endif
