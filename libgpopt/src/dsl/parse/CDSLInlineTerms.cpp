// Lower typed inline terms before validating the common relational tree.
#include "CDSLRuleBindings.h"

#include <algorithm>
#include <unordered_set>

using namespace gpopt;
namespace
{
struct SInlineTerms
{
	std::unordered_set<std::string> names;
	std::unordered_map<std::string, std::string> captures;
	std::vector<std::string> bindings;
	ULONG next = 0;

	// Constructor arguments and premises read captures directly. Only target
	// slots need distinct declarations, shared across repeated occurrences.
	std::string
	TargetSlot(const std::string &name)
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
			bindings.push_back(alias + " := " + name);
		}
		return alias;
	}
};

// Lower surface syntax only. Matching direction, types, scope, constructor
// support and proof/runtime semantics remain owned by the binding pipeline.
std::string
LowerInlineTerm(dsl::DSLRuleParser::TermContext *term, BOOL source, SInlineTerms &state)
{
	if (nullptr != term->SYMBOL())
	{
		const auto name = term->SYMBOL()->getText();
		if (source)
			state.captures.try_emplace(name);
		return name;
	}
	auto &bindings = state.bindings;
	std::string output;
	do
	{
		output = "p" + std::to_string(state.next++);
	} while (!state.names.insert(output).second);
	// Source capture declarations follow the pattern root before its children;
	// target definitions follow their operands. Preserve existing named-rule IDs.
	const size_t slot = bindings.size();
	if (source)
		bindings.emplace_back();
	std::string call = term->ID()->getText() + "(";
	for (auto *operand : term->term())
	{
		if (call.back() != '(')
			call += ',';
		call += LowerInlineTerm(operand, source, state);
	}
	call += ')';
	if (source)
		bindings[slot] = call + " := " + output;
	else
		bindings.push_back(output + " := " + call);
	return output;
}

std::string
LowerInlineOp(dsl::DSLRuleParser::OpContext *op, BOOL source, SInlineTerms &state)
{
	std::string result = op->ID()->getText();
	if (nullptr != op->STAR())
		result += '*';
	if (nullptr != op->symlist())
	{
		result += '<';
		for (auto *term : op->symlist()->term())
		{
			if (result.back() != '<')
				result += ' ';
			const auto slot = LowerInlineTerm(term, source, state);
			result += source ? slot : state.TargetSlot(slot);
		}
		result += '>';
	}
	if (!op->op().empty())
	{
		result += '(';
		for (auto *child : op->op())
		{
			if (result.back() != '(')
				result += ',';
			result += LowerInlineOp(child, source, state);
		}
		result += ')';
	}
	return result;
}
}  // namespace

std::string
gpopt::dslparser::LowerInlineRule(dsl::DSLRuleParser::Rule_Context *tree, antlr4::CommonTokenStream &tokens)
{
	SInlineTerms state;
	for (auto *token : tokens.getTokens())
		if (dsl::DSLRuleParser::SYMBOL == token->getType())
			state.names.insert(token->getText());
	auto &bindings = state.bindings;
	const std::string source = LowerInlineOp(tree->frag(0)->op(), true, state);
	const size_t sourceBindings = bindings.size();
	const std::string target = LowerInlineOp(tree->frag(1)->op(), false, state);
	// Expand lists in place. The normal unary checker must validate every slot.
	auto *constraints = tree->constraints();
	antlr4::TokenStreamRewriter guards(&tokens);
	bool grouped = false;
	if (constraints)
	{
		for (auto *guard : constraints->constraint())
		{
			const auto name = guard->ID()->getText();
			if (name != "ErrorFree" && name != "Deterministic")
				continue;
			const auto symbols = guard->SYMBOL();
			if (symbols.size() < 2)
				continue;
			std::string expanded;
			for (auto *symbol : symbols)
			{
				if (!expanded.empty())
					expanded += ';';
				expanded += name + "(" + symbol->getText() + ")";
			}
			guards.replace(guard->getStart(), guard->getStop(), expanded);
			grouped = true;
		}
	}
	if (bindings.empty() && !grouped)
		return {};
	// Existing policy IDs include declaration order. Emit implicit t-slots
	// first, preserving the order of all explicit bindings and constructors.
	std::stable_partition(bindings.begin() + sourceBindings, bindings.end(),
						  [](const std::string &binding) { return binding.front() == 't'; });
	if (constraints)
		bindings.insert(bindings.begin() + sourceBindings,
			grouped ? guards.getText(constraints->getSourceInterval()) : constraints->getText());
	std::string lowered = source + "|" + target + "|";
	for (const auto &binding : bindings)
	{
		if (lowered.back() != '|')
			lowered += ';';
		lowered += binding;
	}
	return lowered;
}
