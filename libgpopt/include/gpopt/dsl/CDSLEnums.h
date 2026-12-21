// ORCA dispatch for the shared rule language.
#pragma once

#include "gpopt/operators/COperator.h"
#include "libdsl/CDSLRuleKinds.h"

namespace gpopt
{
using namespace gpos;

class CDSLOpKindTable : public CDSLOpSignature
{
public:
	// Sort and Limit both map to LogicalLimit. Input and Bind have no direct root.
	static COperator::EOperatorId Eopid(EDslOpKind edslop, BOOL fDistinct);
	static BOOL FHasPreUnnestRepresentation(EDslOpKind edslop);
	static BOOL FSourceRootDispatchSupported(EDslOpKind edslop, BOOL fDistinct);
};
}  // namespace gpopt
