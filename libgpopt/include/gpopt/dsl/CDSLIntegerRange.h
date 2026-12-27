// Bounds of non-NULL PostgreSQL integer results. Never infer safety from statistics.
#ifndef GPOPT_DSL_INTEGER_RANGE_H
#define GPOPT_DSL_INTEGER_RANGE_H

#include <algorithm>

#include "gpos/base.h"
#include "naucrates/dxl/gpdb_types.h"

namespace gpopt
{
class CExpression;
class CColRef;
}

namespace gpopt::dslproperties
{
struct SIntegerRange
{
	gpos::LINT lo;
	gpos::LINT hi;

	bool NarrowFromScan(CExpression *input, const CColRef *key);

	static SIntegerRange
	Domain(OID type)
	{
		if (type == GPDB_INT2) return {gpos::sint_min, gpos::sint_max};
		if (type == GPDB_INT4) return {gpos::int_min, gpos::int_max};
		GPOS_ASSERT(type == GPDB_INT8);
		return {gpos::lint_min, gpos::lint_max};
	}

	// Operands include every possible non-NULL value, even on unobserved rows.
	bool
	Apply(char op, SIntegerRange left, SIntegerRange right)
	{
		using gpos::LINT;
		if ((op == '%' || op == '/') && right.lo <= 0 && right.hi >= 0)
			return false;
		if (op == '%')
		{
			// PG defines min % -1 as zero. Avoid taking abs(min).
			const LINT bound = right.lo < 0 ? -(right.lo + 1) : right.hi - 1;
			lo = std::max(-bound, std::min<LINT>(0, left.lo));
			hi = std::min(bound, std::max<LINT>(0, left.hi));
			return true;
		}
		if (op == '+')
			return !__builtin_add_overflow(left.lo, right.lo, &lo) &&
				   !__builtin_add_overflow(left.hi, right.hi, &hi);
		if (op == '-')
			return !__builtin_sub_overflow(left.lo, right.hi, &lo) &&
				   !__builtin_sub_overflow(left.hi, right.lo, &hi);
		// On either side of zero, truncating a quotient preserves the corner bounds.
		if (op != '*' && op != '/') return false;
		if (op == '/' && left.lo == gpos::lint_min && right.hi == -1) return false;
		lo = gpos::lint_max;
		hi = gpos::lint_min;
		for (LINT a : {left.lo, left.hi})
			for (LINT b : {right.lo, right.hi})
			{
				LINT value;
				if (op == '/') value = a / b;
				else if (__builtin_mul_overflow(a, b, &value)) return false;
				lo = std::min(lo, value);
				hi = std::max(hi, value);
			}
		return true;
	}
};
}  // namespace gpopt::dslproperties

#endif
