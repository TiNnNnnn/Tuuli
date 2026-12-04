// Private symbol table and binding phases for the ANTLR rule builder.
#ifndef GPOPT_CDSLRuleBindings_H
#define GPOPT_CDSLRuleBindings_H

#include <string>
#include <unordered_map>

#include "DSLRuleParser.h"
#include "gpopt/dsl/CDSLRule.h"

namespace gpopt::dslparser
{
// Per-parse mutable state threaded through the manual walk.
struct SBuildCtx
{
	CMemoryPool *mp;
	EDslSyntax syntax;
	// name -> declared symbol (shared across source & target); the pointer is
	// borrowed (owned by the op/fragment arrays), valid for the parse duration.
	std::unordered_map<std::string, CDSLSymbol *> symtab;
	ULONG next_id = 0;
	BOOL requires_typed_list = false;
	std::string err;

	void
	Fail(const std::string &msg)
	{
		if (err.empty())
		{
			err = msg;
		}
	}
};

std::string LowerInlineRule(dsl::DSLRuleParser::Rule_Context *tree, antlr4::CommonTokenStream &tokens);

BOOL
FDeclareBindings(SBuildCtx &bctx, dsl::DSLRuleParser::ConstraintsContext *ctx,
				 CDSLFragment *source, CDSLFragment *target);

BOOL
FBuildBindings(SBuildCtx &bctx, dsl::DSLRuleParser::ConstraintsContext *ctx,
			   CDSLFragment *source, CDSLFragment *target, ULONG sourceSymbols,
			   const CDSLConstraintArray *constraints,
			   CDSLExpressionDefinitions *definitions);
}  // namespace gpopt::dslparser

#endif
