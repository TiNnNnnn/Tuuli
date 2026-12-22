#include "CDSLLegacySyntax.h"

#include <cstring>

using namespace gpopt;

EDslOpKind
dsllegacy::EdslopAlias(const char *name)
{
	static const struct
	{
		const char *name;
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
		if (0 == std::strcmp(name, alias.name)) return alias.kind;
	}
	return EdslopSentinel;
}

bool
dsllegacy::FConstraint(const char *name, EDslConstraintKind kind)
{
	return 0 == std::strcmp(name, "Eq") || 0 == std::strncmp(name, "Pick", 4) ||
		EdslsymSentinel != CDSLConstraintKindTable::EsymkindEquality(kind) ||
		FExpressionDefinition(kind);
}

bool
dsllegacy::FExpressionDefinition(EDslConstraintKind kind)
{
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
