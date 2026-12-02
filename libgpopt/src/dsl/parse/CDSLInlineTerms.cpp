// Lower typed inline terms before validating the common relational tree.
#include "CDSLRuleBindings.h"

#include <unordered_set>

using namespace gpopt;
namespace
{
// Lower surface syntax only. Matching direction, types, scope, constructor
// support and proof/runtime semantics remain owned by the binding pipeline.
std::string
LowerInlineTerm(dsl::DSLRuleParser::TermContext *term, BOOL source,
				std::unordered_set<std::string> &names, ULONG &next,
				std::vector<std::string> &bindings)
{
	if (nullptr != term->SYMBOL())
		return term->SYMBOL()->getText();
	std::string output;
	do
	{
		output = "p" + std::to_string(next++);
	} while (!names.insert(output).second);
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
		call += LowerInlineTerm(operand, source, names, next, bindings);
	}
	call += ')';
	if (source)
		bindings[slot] = call + " := " + output;
	else
		bindings.push_back(output + " := " + call);
	return output;
}

std::string
LowerInlineOp(dsl::DSLRuleParser::OpContext *op, BOOL source,
			  std::unordered_set<std::string> &names, ULONG &next,
			  std::vector<std::string> &bindings)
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
			result += LowerInlineTerm(term, source, names, next, bindings);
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
			result += LowerInlineOp(child, source, names, next, bindings);
		}
		result += ')';
	}
	return result;
}
}  // namespace

std::string
gpopt::dslparser::LowerInlineRule(dsl::DSLRuleParser::Rule_Context *tree, antlr4::CommonTokenStream &tokens)
{
	std::unordered_set<std::string> names;
	for (auto *token : tokens.getTokens())
		if (dsl::DSLRuleParser::SYMBOL == token->getType())
			names.insert(token->getText());
	ULONG next = 0;
	std::vector<std::string> bindings;
	const std::string source = LowerInlineOp(
		tree->frag(0)->op(), true, names, next, bindings);
	const size_t sourceBindings = bindings.size();
	const std::string target = LowerInlineOp(
		tree->frag(1)->op(), false, names, next, bindings);
	if (!bindings.empty())
	{
		std::string lowered = source + "|" + target + "|";
		for (size_t i = 0; i <= bindings.size(); i++)
		{
			if (i == sourceBindings && nullptr != tree->constraints())
			{
				if (lowered.back() != '|')
					lowered += ';';
				lowered += tree->constraints()->getText();
			}
			if (i == bindings.size())
				break;
			if (lowered.back() != '|')
				lowered += ';';
			lowered += bindings[i];
		}
		return lowered;
	}
	return {};
}
