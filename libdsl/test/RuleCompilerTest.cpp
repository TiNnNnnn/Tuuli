#include "CDSLRuleCompiler.h"

using namespace gpopt;
using namespace gpopt::dslparser;

int
main()
{
	CDSLRuleCompiler rule(EDslSyntax::V2);
	if (!rule.Compile("SemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"
					  "Proj<a4>(InnerJoin<p0 a0 a1>(Input<t0>,Proj*<a5>(Input<t1>)))|"
					  "OutputAttrs(a4,t0);AttrsIntersect(a5,t1,a1);CorrelationEquality(p0,a0,a1);"
					  "AttrsSub(p0,t0,t1);Deterministic(p0)"))
		return 1;
	const auto &dedup = rule.target.children.at(0).children.at(1);
	if (!dedup.star || rule.target.slots.at(1) == dedup.slots.at(1) ||
		rule.premises.at(5).symbols != std::vector<std::string>{"a0", "t0"} ||
		rule.premises.at(6).symbols != std::vector<std::string>{"a1", "t1"})
		return 2;

	// ScalarDeps is overloaded. An unknown operand must not select the first signature.
	using S = CDSLBindingSignatures;
	if (S::PsigBinding("ScalarDeps", 1, {EdslsymAttrs, EdslsymSentinel}) ||
		!S::PsigBinding("ScalarDeps", 1, {EdslsymAttrs, EdslsymFunc}))
		return 3;
	CDSLRuleCompiler invalid(EDslSyntax::V2);
	return invalid.Compile("Filter<p0 a0>(Input<t0>)|Input<t0>|AttrsSub(p0,t0,t0)") ? 4 : 0;
}
