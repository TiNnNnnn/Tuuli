// Resolve untyped Eq from the declared operands before entering the typed IR.
#include "CDSLLegacyParser.h"

using namespace gpopt;

EDslConstraintKind
dsllegacy::EdslconEquality(dslparser::SBuildCtx &ctx, dsl::DSLRuleParser::ConstraintContext *constraint)
{
	const auto symbols = constraint->SYMBOL();
	if (2 != symbols.size())
	{
		ctx.Fail("Eq expects two symbols");
		return EdslconSentinel;
	}
	const auto left = ctx.symtab.find(symbols[0]->getText());
	const auto right = ctx.symtab.find(symbols[1]->getText());
	if (left == ctx.symtab.end() || right == ctx.symtab.end() ||
		left->second->Esymkind() != right->second->Esymkind())
	{
		ctx.Fail("Eq expects two declared symbols of the same type");
		return EdslconSentinel;
	}
	const auto kind = CDSLConstraintKindTable::EdslconEquality(left->second->Esymkind());
	if (EdslconSentinel == kind) ctx.Fail("Eq is not implemented for this symbol type");
	return kind;
}
