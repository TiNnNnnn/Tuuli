// Lower ANTLR terms and clauses directly into the rule builder's binding program.
#include "CDSLRuleBindings.h"

namespace gpopt::dslparser
{
std::string
SBuildCtx::Term(dsl::DSLRuleParser::TermContext *term, BOOL source)
{
	if (auto *symbol = term->SYMBOL())
	{
		const auto name = symbol->getText();
		if (source)
			captures.try_emplace(name);
		return name;
	}
	std::string output;
	do
	{
		output = "p" + std::to_string(next_expr++);
	} while (!names.insert(output).second);

	// Captures precede their children. Constructors follow their operands.
	const size_t slot = bindings.size();
	SBinding binding{source, output, term->ID()->getText(), {}};
	if (source)
		bindings.emplace_back();
	for (auto *operand : term->term())
		binding.operands.push_back(Term(operand, source));
	if (source)
		bindings[slot] = std::move(binding);
	else
		bindings.push_back(std::move(binding));
	return output;
}

// Constructor operands already read captures directly. Only target slots
// need separate declarations, shared across repeated occurrences.
std::string
SBuildCtx::TargetSlot(const std::string &name)
{
	auto it = captures.find(name);
	if (it == captures.end())
		return name;
	auto &alias = it->second;
	if (alias.empty())
	{
		ULONG index = 0;
		do
		{
			alias = name[0] + std::to_string(index++);
		} while (!names.insert(alias).second);
		bindings.push_back({false, alias, {}, {name}});
	}
	return alias;
}

// Proj<a> preserves the ordered columns. Keep the definition next to its input
// so the explicit and compact forms can share a policy identity.
std::string
SBuildCtx::ProjectionSchema(const std::string &attrs)
{
	ULONG index = 0;
	std::string schema;
	do
	{
		schema = "s" + std::to_string(index++);
	} while (!names.insert(schema).second);
	auto pos = premises.begin();
	while (pos != premises.end())
	{
		const auto &symbols = (pos++)->symbols;
		if (!symbols.empty() && symbols.front() == attrs) break;
	}
	premises.insert(pos, SPremise{"SchemaFromAttrs", {schema, attrs}});
	return schema;
}

void
SBuildCtx::AppendClauses(dsl::DSLRuleParser::ConstraintsContext *clauses)
{
	if (!clauses)
		return;
	for (auto *node : clauses->binding())
	{
		SBinding binding{node->pattern != nullptr, node->output->getText(), {}, {}};
		if (node->input)
			binding.operands.push_back(node->input->getText());
		else
		{
			auto *call = node->call();
			binding.constructor = call->ID()->getText();
			for (auto *symbol : call->SYMBOL())
				binding.operands.push_back(symbol->getText());
		}
		bindings.push_back(std::move(binding));
	}
	for (auto *node : clauses->constraint())
	{
		const auto name = node->ID()->getText();
		if (syntax != EDslSyntax::V1 && name == "AttrsSub" && node->SYMBOL().size() == 3)
		{
			auto scope = predicate_scopes.find(node->SYMBOL(0)->getText());
			if (scope == predicate_scopes.end() || scope->second.first.empty())
			{
				Fail("AttrsSub with two domains requires one source predicate with two read sets");
				return;
			}
			premises.push_back({name, {scope->second.first, node->SYMBOL(1)->getText()}});
			premises.push_back({name, {scope->second.second, node->SYMBOL(2)->getText()}});
			continue;
		}
		if (syntax != EDslSyntax::V1 && (name == "ErrorFree" || name == "Deterministic"))
		{
			for (auto *symbol : node->SYMBOL())
				premises.push_back({name, {symbol->getText()}});
			continue;
		}
		SPremise premise{name, {}};
		for (auto *symbol : node->SYMBOL())
			premise.symbols.push_back(symbol->getText());
		premises.push_back(std::move(premise));
	}
}
}  // namespace gpopt::dslparser
