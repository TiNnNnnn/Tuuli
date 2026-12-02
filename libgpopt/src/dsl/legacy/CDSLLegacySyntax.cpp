#include "CDSLLegacySyntax.h"

#include "gpos/common/clibwrapper.h"

using namespace gpopt;

EDslOpKind
dsllegacy::EdslopAlias(const CHAR *name)
{
	static const struct
	{
		const CHAR *name;
		EDslOpKind kind;
	} aliases[] = {
		{"FullOuterJoin", EdslopFullJoin},
		{"LeftSemiJoin", EdslopSemiJoin},
		{"LeftSemiApply", EdslopSemiApply},
		{"LeftAntiSemiJoin", EdslopAntiJoin},
		{"LeftAntiSemiApply", EdslopAntiApply},
		{"LeftAntiSemiJoinNotIn", EdslopAntiJoinNotIn},
		{"LeftAntiSemiApplyNotIn", EdslopAntiApplyNotIn},
		{"LeftOuterApply", EdslopLeftOuterApply},
		{"PlainFilter", EdslopFilter},
		{"SimpleFilter", EdslopFilter},
		{"SubqueryFilter", EdslopInSubFilter},
		{"InSub", EdslopInSubFilter},
		{"ExistsFilter", EdslopExists},
		{"NotExistsFilter", EdslopNotExists},
		{"AnyFilter", EdslopAny},
		{"AllFilter", EdslopAll},
	};
	for (const auto &alias : aliases)
	{
		if (0 == clib::Strcmp(name, alias.name)) return alias.kind;
	}
	return EdslopSentinel;
}

BOOL
dsllegacy::FConstraint(const CHAR *name, EDslConstraintKind kind)
{
	if (0 == clib::Strcmp(name, "Eq") || 0 == clib::Strncmp(name, "Pick", 4) ||
		EdslsymSentinel != CDSLConstraintKindTable::EsymkindEquality(kind))
		return true;
	switch (kind)
	{
		case EdslconExprConcat:
		case EdslconExprSplit:
		case EdslconExprNulls:
		case EdslconPredicateNot:
		case EdslconPredicateNotTrue:
		case EdslconPredicateAnd:
		case EdslconPredicateNullSafeEq:
			return true;
		default:
			return false;
	}
}
