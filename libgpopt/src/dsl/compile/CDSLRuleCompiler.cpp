// Lower ANTLR terms and clauses directly into the rule builder's binding program.
#include "CDSLRuleCompiler.h"

#include <algorithm>
#include <sstream>

namespace gpopt::dslparser
{
void
CDSLRuleCompiler::ReserveSymbols(antlr4::CommonTokenStream &tokens)
{
	for (auto *token : tokens.getTokens())
		if (dsl::DSLRuleParser::SYMBOL == token->getType())
			names.insert(token->getText());
}

BOOL
CDSLRuleCompiler::CompileSlots(EDslOpKind edslop, EDslSortDir edslsort,
							   dsl::DSLRuleParser::SymlistContext *symlist_ctx,
							   EDslSide eside, std::vector<std::string> &slots)
{
	const auto terms = symlist_ctx ? symlist_ctx->term() : std::vector<dsl::DSLRuleParser::TermContext *>{};
	const ULONG written = terms.size();
	const BOOL setOp = EdslopUnion == edslop || EdslopIntersect == edslop || EdslopExcept == edslop;
	const BOOL inferSchema = EdslsideTarget == eside && EDslSyntax::V1 != syntax &&
		((EdslopProj == edslop && 1 == written) || (setOp && 3 == written));
	if (inferSchema)
	{
		for (auto *term : terms)
			if (!term->SYMBOL() || term->getText()[0] != 'a')
			{
				Fail("inferred output schema requires attribute symbols");
				return false;
			}
	}
	const ULONG ul_given = written + (inferSchema ? 1 : 0);

	// MONSOON's checked-in rule corpus predates aggregateOutputAttrs and uses
	// Agg<groupByAttrs aggregateAttrs aggFunc schema havingPred> (5 symbols).
	// Current SQLSolver adds aggregateOutputAttrs as the third symbol (6 total).
	// Accept both wire formats; the matcher/instantiator infer legacy aggregate
	// output columns from schema - groupByAttrs.
	const BOOL fLegacyAgg = EdslopAgg == edslop && 5 == ul_given;
	const BOOL fSelectList = EdslopProj == edslop && 3 == ul_given;
	if ((fLegacyAgg && EDslSyntax::V2 == syntax) ||
		(fSelectList && EDslSyntax::V1 == syntax))
	{
		Fail(fLegacyAgg ? "DSL v2 Agg requires aggregate output attributes" :
							   "explicit Proj lists require DSL v2");
		return false;
	}
	if (EdslopProjectSet == edslop && EDslSyntax::V1 == syntax)
	{
		Fail("ProjectSet requires DSL v2");
		return false;
	}
	requires_typed_list |= inferSchema || fSelectList || EdslopProjectSet == edslop;
	if (!CDSLOpKindTable::FValidSymbolCount(edslop, ul_given))
	{
		// Derive diagnostics from the same signatures used for validation.
		ULONG counts[GPOPT_DSL_MAX_OP_SYMS + 1];
		ULONG n = 0;
		for (ULONG i = 0; i <= GPOPT_DSL_MAX_OP_SYMS; ++i)
			if (CDSLOpKindTable::FValidSymbolCount(edslop, i)) counts[n++] = i;
		std::ostringstream os;
		os << "operator " << CDSLOpKindTable::SzName(edslop) << " expects ";
		for (ULONG i = 0; i < n; ++i)
		{
			if (0 != i) os << (2 == n ? " or " : (i + 1 == n ? ", or " : ", "));
			os << counts[i];
		}
		os << " symbol(s) in <...>, got " << ul_given;
		Fail(os.str());
		return false;
	}

	slots.reserve(ul_given);
	for (ULONG ul = 0; ul < ul_given; ul++)
	{
		// Slot 1 is the output schema. Set inputs keep their positional maps.
		auto *term = inferSchema && ul == 1 ? nullptr : terms[inferSchema && ul > 1 ? ul - 1 : ul];
		if (EDslSyntax::V1 == syntax && (!term || !term->SYMBOL()))
		{
			Fail("inline expressions require DSL v2");
			return false;
		}
		std::string name = term ? Term(term, EdslsideSource == eside)
			: SchemaFromAttrs(slots.front());
		if (EdslsideTarget == eside && EDslSyntax::V1 != syntax)
			name = TargetSlot(name);
		const EDslSymbolKind esymk =
			CDSLOpKindTable::EsymkindAt(edslop, ul, ul_given, edslsort);
		if (EdslsideSource == eside && EdslsymPred == esymk && term->SYMBOL() &&
			EDslSyntax::V1 != syntax)
		{
			// Predicate slots carry two read sets (left/right or local/outer).
			// An Apply correlation slot belongs to its input, not the predicate.
			auto [it, fresh] = predicate_scopes.try_emplace(name);
			if (fresh && ul + 2 < ul_given &&
				EdslsymAttrs == CDSLOpKindTable::EsymkindAt(edslop, ul + 1, ul_given, edslsort) &&
				EdslsymAttrs == CDSLOpKindTable::EsymkindAt(edslop, ul + 2, ul_given, edslsort))
				it->second = {terms[ul + 1]->getText(), terms[ul + 2]->getText()};
			else
				it->second = {};
		}
		slots.push_back(std::move(name));
	}
	return true;
}

std::string
CDSLRuleCompiler::Term(dsl::DSLRuleParser::TermContext *term, BOOL source)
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
CDSLRuleCompiler::TargetSlot(const std::string &name)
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

// Preserve the ordered output columns. Keep the definition next to its input
// so the explicit and compact forms can share a policy identity.
std::string
CDSLRuleCompiler::SchemaFromAttrs(const std::string &attrs)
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
CDSLRuleCompiler::BeginTarget(dsl::DSLRuleParser::ConstraintsContext *clauses)
{
	if (!clauses)
	{
		target_start = bindings.size();
		return;
	}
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
	target_start = bindings.size();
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

void
CDSLRuleCompiler::FinishTarget()
{
	// Policy IDs include binding order. Keep implicit table references first.
	std::stable_partition(bindings.begin() + target_start, bindings.end(),
		[](const SBinding &b) { return b.output.front() == 't'; });
}
}  // namespace gpopt::dslparser
