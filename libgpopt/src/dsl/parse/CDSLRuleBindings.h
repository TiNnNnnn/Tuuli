// Private symbol table and binding phases for the ANTLR rule builder.
#ifndef GPOPT_CDSLRuleBindings_H
#define GPOPT_CDSLRuleBindings_H

#include <string>
#include <unordered_map>

#include "../compile/CDSLRuleCompiler.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLRule.h"

namespace gpopt::dslparser
{
struct SBuildCtx
{
	SBuildCtx(CMemoryPool *pool, EDslSyntax syntax) : mp(pool), compiler(syntax) {}

	CMemoryPool *mp;
	CDSLRuleCompiler compiler;
	// name -> declared symbol (shared across source & target); the pointer is
	// borrowed (owned by the op/fragment arrays), valid for the parse duration.
	std::unordered_map<std::string, CDSLSymbol *> symtab;
	ULONG next_id = 0;

	void Fail(const std::string &msg) { compiler.Fail(msg); }
};

BOOL
FDeclareBindings(SBuildCtx &bctx, CDSLFragment *source, CDSLFragment *target);

BOOL
FBuildBindings(SBuildCtx &bctx, CDSLFragment *source, CDSLFragment *target, ULONG sourceSymbols,
			   const CDSLConstraintArray *constraints,
			   CDSLExpressionDefinitions *definitions);
}  // namespace gpopt::dslparser

#endif
