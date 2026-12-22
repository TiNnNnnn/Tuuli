// Resolve aliases and overloaded constructors before backend symbol allocation.
#include "CDSLRuleCompiler.h"
#include "CDSLLegacySyntax.h"

namespace gpopt::dslparser
{
bool
CDSLRuleCompiler::ResolveBindings()
{
	if (bindings.empty()) return true;

	using Constraints = CDSLConstraintKindTable;
	for (const auto &con : premises)
	{
		const auto kind = Constraints::Parse(con.name.c_str());
		// Legacy list definitions can infer target slots that typed bindings must supply.
		if (dsllegacy::FExpressionDefinition(kind))
		{
			Fail("cannot mix typed bindings with legacy expression definition " + con.name);
			return false;
		}
		if (!Constraints::FBindingMetadata(kind) ||
			con.symbols.size() != Constraints::UlArity(kind)) continue;
		for (size_t i = 0; i < con.symbols.size(); ++i)
		{
			auto &type = names.at(con.symbols[i]);
			if (type == EdslsymSentinel) type = Constraints::EsymkindDerivedOutput(kind, i);
		}
	}

	// The legacy ExprList decompositions have no executable Tuuli signature.
	if (proof_only) return true;
	if (mode != ECompilerInput::Tuuli)
		for (const auto &b : bindings)
			if (b.constructor.rfind("ExprList", 0) == 0) return true;

	std::vector<size_t> pending;
	for (bool match : {true, false})
		for (size_t i = 0; i < bindings.size(); ++i)
			if (bindings[i].match == match) pending.push_back(i);

	// Publish a complete signature only when exactly one overload fits.
	std::vector<EDslSymbolKind> types;
	while (!pending.empty())
	{
		size_t unresolved = 0;
		for (size_t index : pending)
		{
			auto &b = bindings[index];
			auto &output = names.at(b.output);
			if (b.constructor.empty())
			{
				auto &input = names.at(b.operands.front());
				if (output == EdslsymSentinel) output = input;
				if (input == EdslsymSentinel) input = output;
				if (output == EdslsymSentinel || input != output)
				{
					pending[unresolved++] = index;
					continue;
				}
			}
			else
			{
				types.assign(1, output);
				for (const auto &operand : b.operands) types.push_back(TypeOf(operand));
				const auto *sig = CDSLBindingSignatures::PsigBinding(
					b.constructor.c_str(), b.operands.size(), types);
				if (!sig)
				{
					pending[unresolved++] = index;
					continue;
				}
				b.kind = sig->kind;
				output = sig->types[0];
				for (size_t i = 0; i < b.operands.size(); ++i)
				{
					auto &type = names.at(b.operands[i]);
					if (type != EdslsymSentinel && type != sig->types[i + 1])
					{
						Fail("incompatible uses of expression symbol " + b.operands[i]);
						return false;
					}
					type = sig->types[i + 1];
				}
			}
			declaration_order.push_back(index);
		}
		if (pending.size() == unresolved)
		{
			Fail("unsupported, conflicting or ambiguous expression binding types");
			return false;
		}
		pending.resize(unresolved);
	}
	return true;
}
}  // namespace gpopt::dslparser
