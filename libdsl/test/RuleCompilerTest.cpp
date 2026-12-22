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
	if (invalid.Compile("Filter<p0 a0>(Input<t0>)|Input<t0>|AttrsSub(p0,t0,t0)")) return 4;

	const std::string compact = "Proj<a0>(Union<a1 a2 a3>(Proj*<a4 s0>(Input<t0>),Input<t1>))";
	CDSLRuleCompiler fragment(EDslSyntax::Compat, ECompilerInput::ProofTemplate);
	if (!fragment.Compile(compact) || fragment.source.slots.at(1) != "s1" ||
		fragment.source.children.at(0).slots != std::vector<std::string>{"a1", "s2", "a2", "a3"})
		return 5;
	CDSLRuleCompiler source(EDslSyntax::Compat, ECompilerInput::ProofRule);
	if (source.Compile(compact + "|Input<t0>|")) return 6;

	CDSLRuleCompiler typed(EDslSyntax::V2);
	if (!typed.Compile("Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(RowNumber<a0 o0 r0>(Input<t0>))|"
					   "OutputAttrs(a2,r0);AttrsUnion(s1,s0,a2);AttrsUnion(a1,a0,a2);OutputAttrs(a3,t0)"))
		return 7;
	if (typed.premises.at(0).name != "RankAttrs" || typed.premises.at(1).name != "SchemaUnion" ||
		typed.premises.at(2).name != "AttrsUnion" || typed.premises.at(3).name != "OutputAttrs") return 8;

	CDSLRuleCompiler forward(EDslSyntax::V2);
	if (!forward.Compile("Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t0>)|"
						 "a1 := ScalarDeps(p2);p2 := p1;p1 := Not(p0);a2 := a3;OutputAttrs(a3,t0)") ||
		forward.TypeOf("p2") != EdslsymPred || forward.TypeOf("a2") != EdslsymAttrs ||
		forward.bindings.front().kind != EdslexprScalarDeps ||
		forward.declaration_order != std::vector<size_t>{1, 2, 3, 4, 0}) return 9;
	for (const auto *clause : {"a0 := ScalarDeps(p0)", "a0 := t0", "n0 := Column(n0)"})
	{
		CDSLRuleCompiler bad(EDslSyntax::V2);
		if (bad.Compile(std::string("Proj<a0 s0>(Input<t0>)|Input<t0>|") + clause)) return 10;
	}
	return 0;
}
