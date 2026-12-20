// Private symbol table and binding phases for the ANTLR rule builder.
#ifndef GPOPT_CDSLRuleBindings_H
#define GPOPT_CDSLRuleBindings_H

#include <string>
#include <unordered_map>
#include <unordered_set>

#include "DSLRuleParser.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLRule.h"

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

// Per-parse mutable state threaded through the manual walk.
struct SBuildCtx
{
	CMemoryPool *mp;
	EDslSyntax syntax;
	// name -> declared symbol (shared across source & target); the pointer is
	// borrowed (owned by the op/fragment arrays), valid for the parse duration.
	std::unordered_map<std::string, CDSLSymbol *> symtab;
	std::vector<SBinding> bindings;
	std::vector<SPremise> premises;
	std::unordered_set<std::string> names;
	std::unordered_map<std::string, std::string> captures;
	// A predicate used at multiple source sites has no implicit scope.
	std::unordered_map<std::string, std::pair<std::string, std::string>> predicate_scopes;
	ULONG next_expr = 0;
	ULONG next_id = 0;
	BOOL requires_typed_list = false;
	std::string err;

	std::string Term(dsl::DSLRuleParser::TermContext *term, BOOL source);
	std::string TargetSlot(const std::string &name);
	std::string ProjectionSchema(const std::string &attrs);
	void AppendClauses(dsl::DSLRuleParser::ConstraintsContext *clauses);

	void
	Fail(const std::string &msg)
	{
		if (err.empty())
		{
			err = msg;
		}
	}
};

BOOL
FDeclareBindings(SBuildCtx &bctx, CDSLFragment *source, CDSLFragment *target);

BOOL
FBuildBindings(SBuildCtx &bctx, CDSLFragment *source, CDSLFragment *target, ULONG sourceSymbols,
			   const CDSLConstraintArray *constraints,
			   CDSLExpressionDefinitions *definitions);
}  // namespace gpopt::dslparser

#endif
