// Read the aggregate operands once for source matching and target construction.
#ifndef GPOPT_CDSLAggSymbols_H
#define GPOPT_CDSLAggSymbols_H

#include "gpopt/dsl/CDSLRule.h"

namespace gpopt::dslir
{
struct SAggSymbols
{
	const CDSLSymbol *group;
	const CDSLSymbol *inputs;
	const CDSLSymbol *outputs;
	const CDSLSymbol *functions;
	const CDSLSymbol *schema;
	const CDSLSymbol *having;

	static BOOL
	FRead(const CDSLOp *op, SAggSymbols *result)
	{
		const auto *symbols = op->Pdrgpsym();
		if (EdslopAgg != op->Edslop() || 1 != op->UlChildren() ||
			nullptr == symbols || (5 != symbols->Size() && 6 != symbols->Size()))
			return false;

		// v1 can omit the output operand. Both layouts end in function, schema, HAVING.
		const ULONG tail = symbols->Size() - 3;
		*result = {(*symbols)[0], (*symbols)[1], 6 == symbols->Size() ? (*symbols)[2] : nullptr,
				   (*symbols)[tail], (*symbols)[tail + 1], (*symbols)[tail + 2]};
		return true;
	}
};
}  // namespace gpopt::dslir

#endif
