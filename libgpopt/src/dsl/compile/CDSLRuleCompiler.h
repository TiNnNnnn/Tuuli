// Per-rule lowering. Slot names, bindings and premises precede typed IR allocation.
#ifndef GPOPT_CDSLRuleCompiler_H
#define GPOPT_CDSLRuleCompiler_H

#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "DSLRuleParser.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"

namespace gpopt::dslparser
{
// Named and inline bindings share one type-inference pass. An empty constructor
// denotes a reference. The resolved kind is consumed by FBuildBindings.
struct SBinding
{
	BOOL match;
	std::string output;
	std::string constructor;
	std::vector<std::string> operands;
	EDslExpressionKind kind = EdslexprRef;
};

struct SPremise
{
	std::string name;
	std::vector<std::string> symbols;
};

class CDSLRuleCompiler
{
private:
	std::unordered_set<std::string> names;
	std::unordered_map<std::string, std::string> captures;
	// A predicate used at multiple source sites has no implicit scope.
	std::unordered_map<std::string, std::pair<std::string, std::string>> predicate_scopes;
	ULONG next_expr = 0;
	size_t target_start = 0;

	std::string Term(dsl::DSLRuleParser::TermContext *term, BOOL source);
	std::string TargetSlot(const std::string &name);
	std::string SchemaFromAttrs(const std::string &attrs);

public:
	explicit CDSLRuleCompiler(EDslSyntax dialect) : syntax(dialect) {}

	const EDslSyntax syntax;
	std::vector<SBinding> bindings;
	std::vector<SPremise> premises;
	BOOL requires_typed_list = false;
	std::string err;

	void ReserveSymbols(antlr4::CommonTokenStream &tokens);
	BOOL CompileSlots(EDslOpKind op, EDslSortDir sort, dsl::DSLRuleParser::SymlistContext *list,
					  EDslSide side, std::vector<std::string> &slots);
	void BeginTarget(dsl::DSLRuleParser::ConstraintsContext *clauses);
	void FinishTarget();

	void
	Fail(const std::string &msg)
	{
		if (err.empty())
		{
			err = msg;
		}
	}
};

}  // namespace gpopt::dslparser

#endif
