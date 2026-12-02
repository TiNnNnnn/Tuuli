#ifndef GPOPT_CDSLLegacyParser_H
#define GPOPT_CDSLLegacyParser_H

#include "../parse/CDSLRuleBindings.h"

namespace gpopt::dsllegacy
{
EDslConstraintKind EdslconEquality(dslparser::SBuildCtx &ctx, dsl::DSLRuleParser::ConstraintContext *constraint);
}

#endif
