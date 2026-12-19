#ifndef GPOPT_CXformDSLRule_H
#define GPOPT_CXformDSLRule_H

#include "gpopt/xforms/CXformExploration.h"

namespace gpopt
{
// Each registered xform supplies its own pattern, id and trace name.
class CXformDSLRule : public CXformExploration
{
protected:
	explicit CXformDSLRule(CExpression *pattern) : CXformExploration(pattern) {}

	// Materialize complete children so that DSL patterns can inspect subtrees.
	static CExpression *PexprWithTreeChildren(CMemoryPool *mp, COperator *root,
											 ULONG arity);

public:
	EXformPromise Exfp(CExpressionHandle &handle) const override;
	void Transform(CXformContext *, CXformResult *, CExpression *) const override;
};
}  // namespace gpopt

#endif  // !GPOPT_CXformDSLRule_H
