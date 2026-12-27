// Per-rule lowering. Slot names, bindings and premises precede typed IR allocation.
#ifndef GPOPT_CDSLRuleCompiler_H
#define GPOPT_CDSLRuleCompiler_H

#include <string>
#include <unordered_map>
#include <vector>

#include "DSLRuleParser.h"
#include "CDSLRuleKinds.h"
#include "CDSLBindingSignatures.h"

namespace gpopt::dslparser
{
// Named and inline bindings share one type-inference pass. An empty constructor
// denotes a reference. The resolved kind is consumed by FBuildBindings.
struct SBinding
{
	bool match;
	std::string output;
	std::string constructor;
	std::vector<std::string> operands;
	EDslExpressionKind kind = EdslexprRef;

	// Legacy decompositions also bind target Apply metadata.
	bool IsLegacyDecomposition() const { return constructor.rfind("ExprList", 0) == 0; }
};

struct SPremise
{
	std::string name;
	std::vector<std::string> symbols;
};

struct SOperator
{
	std::string token;
	EDslOpKind kind;
	bool star;
	EDslSortDir sort;
	EDslAggFuncKind function;
	std::vector<std::string> slots;
	std::vector<SOperator> children;
};

enum class ECompilerInput { Tuuli, ProofRule, ProofTemplate };

class CDSLRuleCompiler
{
private:
	// Reserve names before assigning slot, metadata and expression types.
	std::unordered_map<std::string, EDslSymbolKind> names;
	bool proof_only = false;
	std::unordered_map<std::string, std::string> captures;
	// A predicate used at multiple source sites has no implicit scope.
	std::unordered_map<std::string, std::pair<std::string, std::string>> predicate_scopes;
	std::uint32_t next_expr = 0;
	size_t target_start = 0;

	std::string Term(dsl::DSLRuleParser::TermContext *term, bool source);
	std::string TargetSlot(const std::string &name);
	std::string SchemaFromAttrs(const std::string &attrs);

	void ReserveSymbols(antlr4::CommonTokenStream &tokens);
	bool CompileSlots(EDslOpKind op, EDslSortDir sort, dsl::DSLRuleParser::SymlistContext *list,
					  EDslSide side, std::vector<std::string> &slots);
	void BeginTarget(dsl::DSLRuleParser::ConstraintsContext *clauses);
	void FinishTarget();
	bool ResolveBindings();
	bool CompileOperator(dsl::DSLRuleParser::OpContext *node, EDslSide side, SOperator &op);

public:
	explicit CDSLRuleCompiler(EDslSyntax dialect, ECompilerInput input = ECompilerInput::Tuuli)
		: syntax(dialect), mode(input) {}

	const EDslSyntax syntax;
	const ECompilerInput mode;
	std::vector<SBinding> bindings;
	// Declaration order preserves Tuuli symbol IDs. The program retains rule order.
	std::vector<size_t> declaration_order;
	EDslSymbolKind TypeOf(const std::string &name) const { return names.at(name); }
	std::vector<SPremise> premises;
	bool requires_typed_list = false;
	std::string err;

	SOperator source, target;
	bool inferred_schema = false;
	bool Compile(const std::string &rule);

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
