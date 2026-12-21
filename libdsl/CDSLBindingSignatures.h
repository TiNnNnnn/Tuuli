#pragma once

#include "CDSLRuleKinds.h"
#include <cstddef>
#include <vector>

namespace gpopt
{
enum EDslExpressionKind
{
	EdslexprAnd = 0,
	EdslexprNullSafeEq,
	EdslexprExists,
	EdslexprNotExists,
	EdslexprAny,
	EdslexprAll,
	EdslexprCompare,
	EdslexprScalarSubquery,
	EdslexprNulls,
	EdslexprNotTrue,
	EdslexprNot,
	EdslexprRef,
	EdslexprOr,
	EdslexprItem,
	EdslexprBoolValue,
	EdslexprCase,
	EdslexprValueBool,
	EdslexprCall,
	EdslexprArgs,
	EdslexprColumn,
	EdslexprScalarDeps,
	EdslexprConcat,
	EdslexprContext,
	EdslexprSentinel
};

class CDSLBindingSignatures
{
public:
	// Public constructors only; legacy constraints have different signatures.
	struct SBindingSignature
	{
		EDslExpressionKind kind;
		const char *name;
		std::uint32_t arity;
		EDslSymbolKind types[5];  // Result first, then operands.
	};
	static const SBindingSignature *Signatures(std::size_t &count);
	static const SBindingSignature *PsigBinding(const char *name, std::uint32_t arity,
		const std::vector<EDslSymbolKind> &types = {});
	static const SBindingSignature *PsigBinding(EDslExpressionKind kind,
		std::uint32_t arity, const std::vector<EDslSymbolKind> &types = {});
	static const char *SzBindingName(EDslExpressionKind kind);
};
}  // namespace gpopt
