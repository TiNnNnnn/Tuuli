//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLParserTest.cpp
//
//	@doc:
//		Unit tests for the DSL rule parser and loader. Uses only public entry
//		points (CDSLRuleParser::PdslruleParse, CDSLRuleLoader::*). Rules used
//		here are real, WeTune-proven rules taken from the MONSOON corpus, one
//		per operator, so the tests double as a coverage check over the operator
//		vocabulary.
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLParserTest.h"

#include <string>
#include <utility>

#include "gpos/common/CAutoRef.h"

#include "gpos/io/COstreamString.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/dsl/ir/CDSLOpTraversal.h"
#include "gpopt/dsl/CDSLRuleLoader.h"
#include "gpopt/dsl/CDSLRuleParser.h"

using namespace gpopt;

namespace
{
// Parse sz_dsl and return the rule (or NULL). Caller releases.
CDSLRule *
Parse(CMemoryPool *mp, const CHAR *sz_dsl)
{
	CWStringDynamic strErr(mp);
	return CDSLRuleParser::PdslruleParse(mp, sz_dsl, nullptr, &strErr);
}

// Render a rule to its canonical DSL text into a UTF-8-ish CHAR comparison
// via a wide dynamic string, then compare to expected (wide).
BOOL
FRoundTrips(CMemoryPool *mp, const CHAR *sz_dsl)
{
	CDSLRule *rule = Parse(mp, sz_dsl);
	if (nullptr == rule)
	{
		return false;
	}
	CWStringDynamic str(mp);
	COstreamString oss(&str);
	IOstream &os = oss;
	rule->OsPrint(os);
	rule->Release();

	// build expected wide string from sz_dsl
	CWStringConst expected(mp, sz_dsl);
	return str.Equals(&expected);
}

GPOS_RESULT
EresOpTraversal()
{
	CAutoMemoryPool amp;
	CDSLRule *rule = Parse(amp.Pmp(),
		"Union(Input<t0>,Input<t1>)|Input<t2>|t2 := t0");
	if (nullptr == rule)
		return GPOS_FAILED;
	const CDSLOp *root = rule->PfragSrc()->PopRoot();
	const CDSLOp *expected[] = {root, (*root)[0], (*root)[1]};
	const auto check = [&](const CDSLOp *stop, ULONG count) {
		ULONG visited = 0;
		BOOL ordered = true;
		const BOOL found = dslir::FAnyOp(root, [&](const CDSLOp &node) {
			ordered = ordered && visited < GPOS_ARRAY_SIZE(expected) &&
					  expected[visited] == &node;
			++visited;
			return &node == stop;
		});
		return ordered && visited == count && found == (nullptr != stop);
	};
	const BOOL valid = check(root, 1) && check((*root)[0], 2) &&
		check((*root)[1], 3) && check(nullptr, 3);
	rule->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
EresVersionedLibrary()
{
	CAutoMemoryPool amp;
	auto *mp = amp.Pmp();
	CWStringDynamic errors(mp);
	const char *v1 = "Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)";
	const char *v2 = "Filter<Not(p0) a0>(Input<t0>)|Input<t1>|t1 := t0";
	const char *mixed = "Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
						"TableEq(t1,t0);p1 := p0;a1 := a0";
	for (auto syntax : {EDslSyntax::Compat, EDslSyntax::V1, EDslSyntax::V2})
	{
		// A proof-only spelling must not silently become an executable rule.
		for (auto text : {"Input<source>|Input<t1>|t1 := source",
						  "Rank<a0 o0 r0>(Input<t0>)|Input<t1>|t1 := t0",
						  "SortAscNullsFirst<a0>(Input<t0>)|Input<t1>|t1 := t0"})
		{
			CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp, text, nullptr, &errors, syntax));
			if (rule.Value() || !errors.Length()) return GPOS_FAILED;
		}
		// Never defer malformed list constructors to a match on a live plan.
		const std::string lists = "Compute<e0 a0 s0>(Compute<e1 a1 s1>(Input<t0>))|"
			"Compute<e3 a3 s3>(Compute<e2 a2 s2>(Input<t1>))|";
		for (const auto &[definition, wellTyped] : {
			std::pair{"ExprSplit(e2,e3,e0,e1)", true}, {"ExprConcat(e2,e0,e1)", true},
			{"ExprSplit(e2,a3,e0,e1)", false}, {"ExprConcat(e2,e0,a1)", false}})
		{
			const bool valid = syntax != EDslSyntax::V2 && wellTyped;
			CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(
				mp, (lists + definition).c_str(), nullptr, &errors, syntax));
			if (valid != (rule.Value() != nullptr) || (!valid && !errors.Length())) return GPOS_FAILED;
		}
		const char *expansion = "ProjectSet<e0 a0 s0>(Input<t0>)|Input<t1>|t1 := t0";
		CAutoRef<CDSLRule> expanded(CDSLRuleParser::PdslruleParse(mp, expansion, nullptr, &errors, syntax));
		if ((syntax != EDslSyntax::V1) != (nullptr != expanded.Value()) ||
			(expanded.Value() && !expanded->FUsesTypedBindings())) return GPOS_FAILED;
		for (auto text : {v1, v2, mixed})
		{
			CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp, text, nullptr, &errors, syntax));
			const bool valid = syntax == EDslSyntax::Compat ||
				(syntax == EDslSyntax::V1 && text == v1) || (syntax == EDslSyntax::V2 && text == v2);
			if (valid != (nullptr != rule.Value()) ||
				(valid && (rule->FUsesTypedBindings() != (text != v1) ||
						   rule->Pexprdefs()->FHasLegacyEqualities() != (text != v2))))
				return GPOS_FAILED;
		}
	}
	// Equality declarations are symmetric, but do not imply direct edges through a third symbol.
	CAutoRef<CDSLRule> chain(Parse(mp,
		"Filter<p0 a0>(Filter<p1 a1>(Filter<p2 a2>(Input<t0>)))|Input<t1>|"
		"AttrsEq(a0,a1);AttrsEq(a2,a1);TableEq(t1,t0)"));
	if (!chain.Value()) return GPOS_FAILED;
	const auto *first = chain->PfragSrc()->PopRoot();
	const auto *a0 = (*first->Pdrgpsym())[1];
	const auto *a1 = (*(*first)[0]->Pdrgpsym())[1];
	const auto *a2 = (*(*(*first)[0])[0]->Pdrgpsym())[1];
	const auto *peers = chain->Pexprdefs()->EqualityPeers(a1);
	const auto *end = chain->Pexprdefs()->EqualityPeers(a0);
	if (!peers || peers->size() != 2 || (*peers)[0] != a0 || (*peers)[1] != a2 ||
		!end || end->size() != 1 || (*end)[0] != a1) return GPOS_FAILED;
	for (const auto *bad : {"Input<t0>|Input<t1>|AttrsEq(t1,t0)",
						   "Filter<p0 a0>(Input<t0>)|Input<t1>|PredicateEq(a0,p0)"})
	{
		CAutoRef<CDSLRule> rule(Parse(mp, bad));
		if (rule.Value()) return GPOS_FAILED;
	}
	// Unbound targets, old operator aliases and old constructors must stay out of strict v2.
	for (auto text : {"Input<t0>|Input<t1>", "SimpleFilter<p0 a0>(Input<t0>)|Input<t1>|t1 := t0",
			"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|t1 := t0;a1 := a0;PredicateNot(p1,p0)"})
	{
		CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp, text, nullptr, &errors, EDslSyntax::V2));
		if (nullptr != rule.Value() || 0 == errors.Length()) return GPOS_FAILED;
	}
	const std::string library = std::string("# syntax: v1\n") + v1 + "\n# syntax: v2\n" + v2;
	CDSLRuleLoader::SLoadStats stats;
	CAutoRef<CDSLRuleArray> rules(CDSLRuleLoader::PdrgpdslruleLoadBuffer(mp, library.c_str(), true, &stats, &errors));
	if (nullptr == rules.Value() || 2 != stats.ul_admitted || 0 != stats.ul_failed ||
		(*rules.Value())[0]->FUsesTypedBindings() || !(*rules.Value())[1]->FUsesTypedBindings() ||
		4 != (*rules.Value())[1]->UlSourceLine()) return GPOS_FAILED;
	for (const auto &invalid : {library, std::string("# syntax: v3")})
	{
		CAutoRef<CDSLRuleArray> rejected(CDSLRuleLoader::PdrgpdslruleLoadBuffer(
			mp, invalid.c_str(), true, &stats, &errors, EDslSyntax::V1));
		if (nullptr != rejected.Value() || 1 != stats.ul_failed || 0 != stats.ul_admitted) return GPOS_FAILED;
	}
	return GPOS_OK;
}

GPOS_RESULT
EresSurfaceEquality()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	const CHAR *templates[] = {
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|",
		"Agg<a0 a1 f0 s0 p0>(Input<t0>)|Agg<a2 a3 f1 s1 p1>(Input<t1>)|",
		"Limit<n0 n1>(Input<t0>)|Limit<n2 n3>(Input<t1>)|",
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|",
		"WindowRows<a0 o0 w0>(Input<t0>)|WindowRows<a1 o1 w1>(Input<t1>)|",
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|",
		"RowNumber<a0 o0 r0>(Input<t0>)|RowNumber<a1 o1 r1>(Input<t1>)|",
		"Filter<Not(Not(p0)) a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|",
	};
	const CHAR *constraints[] = {
		"TableEq(t1,t0);AttrsEq(a1,a0);PredicateEq(p1,p0)",
		"TableEq(t1,t0);AttrsEq(a2,a0);AttrsEq(a3,a1);FuncEq(f1,f0);SchemaEq(s1,s0);PredicateEq(p1,p0)",
		"TableEq(t1,t0);ScalarEq(n2,n0);ScalarEq(n3,n1)",
		"TableEq(t1,t0);ExprListEq(e1,e0);AttrsEq(a1,a0);SchemaEq(s1,s0)",
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);WindowEq(w1,w0)",
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);WindowEq(w1,w0);FrameEq(m1,m0)",
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);RankEq(r1,r0)",
		"TableEq(t1,t0);AttrsEq(a1,a0);p1 := p0",
	};
	for (ULONG i = 0; i < GPOS_ARRAY_SIZE(templates); i++)
	{
		std::string compact = constraints[i];
		for (const CHAR *name : {"TableEq", "AttrsEq", "PredicateEq", "SchemaEq",
				"FuncEq", "ScalarEq", "ExprListEq", "OrderEq", "WindowEq", "FrameEq", "RankEq"})
		{
			std::string::size_type pos = 0;
			while ((pos = compact.find(name, pos)) != std::string::npos)
				compact.replace(pos, std::string(name).size(), "Eq");
		}
		const std::string typed = std::string(templates[i]) + constraints[i];
		CDSLRule *legacy = Parse(mp, typed.c_str());
		CDSLRule *surface = Parse(mp, (std::string(templates[i]) + compact).c_str());
		const BOOL same = nullptr != legacy && nullptr != surface &&
			std::string(legacy->SzIdentity()) == surface->SzIdentity();
		CRefCount::SafeRelease(legacy);
		CRefCount::SafeRelease(surface);
		if (!same) return GPOS_FAILED;
	}
	for (const CHAR *invalid : {"Eq(t0,a0)", "Eq(t0,p9)", "Eq(p8,p9)",
			"Eq(t0)", "Eq(t0,t1,t0)", "Eq(t0,,t1)"})
	{
		CDSLRule *rule = Parse(mp, (std::string(templates[0]) + invalid).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	// A misleading symbol prefix does not change the declared table type.
	CDSLRule *misnamed = Parse(mp, "Input<a0>|Input<a1>|Eq(a1,a0)");
	const BOOL typed = nullptr != misnamed &&
		EdslconTableEq == (*misnamed->Pdrgpcon())[0]->Edslcon();
	CRefCount::SafeRelease(misnamed);
	return typed ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
EresInlineExpressions()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	const CHAR *valid[] = {
		"Limit<n0 n1>(Input<t0>)|Limit<n2 n3>(Input<t1>)|"
		"t1 := t0;n2 := n0;n3 := n1",
		"Limit<n0 n1>(Filter<p0 a0>(Input<t0>))|"
		"Limit<n2 n3>(Filter<Not(Not(p0)) a1>(Input<t1>))|"
		"t1 := t0;a1 := a0;n2 := n0;n3 := n1;ScalarOne(n0);ScalarZero(n1)",
		// Syntax validation is not an equivalence certificate.
		"CTEAnchor(Limit<n0 n1>(Input<t0>))|Input<t1>|t1 := t0",
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|"
		"t1 := t0;a1 := a0;o1 := o0;m1 := m2;m2 := m0;w1 := w2;w2 := w0",
		"WindowRows<a0 o0 w0>(Input<t0>)|WindowRows<a1 o1 w1>(Input<t1>)|"
		"t1 := t0;a1 := a0;o1 := o0;w1 := w2;w2 := w0",
		"RowNumber<a0 o0 r0>(Input<t0>)|RowNumber<a1 o1 r1>(Input<t1>)|"
		"t1 := t0;a1 := a0;o1 := o0;r1 := r2;r2 := r0",
		"CTEConsumer<t0>|Input<t1>|t1 := t0",
		"CTEAnchor(Input<t0>)|Input<t1>|t1 := t0",
		"CTEAnchor(Filter<Not(Not(p0)) a0>(Input<t0>))|"
		"Filter<p1 a1>(Input<t1>)|t1 := t0;p1 := p0;a1 := a0",
		"SortBy<o0>(CTEAnchor(Input<t0>))|SortBy<o1>(Input<t1>)|t1 := t0;o1 := o0",
		"Filter<p0 a0>(CTEConsumer<t0>)|Filter<p1 a1>(Input<t1>)|"
		"t1 := t0;p1 := p0;a1 := a0",
		"SortBy<o0>(CTEConsumer<t0>)|SortBy<o1>(Input<t1>)|t1 := t0;o1 := o0",
		"Compute<Item(Column(a0),a1,e0) a2 s0>(Input<t0>)|"
		"Compute<Item(Column(a3),a1,e0) a4 s1>(Input<t1>)|"
		"t1 := t0;a3 := a0;a4 := a2;s1 := s0",
		"Filter<Any(c0,Args(n0,Args()),a8,t2) a0>(Input<t0>)|"
		"Filter<Any(c1,Args(n0,Args()),a8,t3) a1>(Input<t1>)|"
		"t1 := t0;t3 := t2;a1 := a0;c1 := c0",
		"Filter<All(c0,Args(n0,Args()),a8,t2) a0>(Input<t0>)|"
		"Filter<All(c1,Args(n0,Args()),a8,t3) a1>(Input<t1>)|"
		"t1 := t0;t3 := t2;a1 := a0;c1 := c0",
		"Proj<a0 s0 Item(Subquery(a2,t2),a3,e0)>(Input<t0>)|"
		"Proj<a1 s1 Item(Subquery(a2,t2),a3,e0)>(Input<t1>)|"
		"t1 := t0;a1 := a0;s1 := s0",
		"Filter<Exists(t2) a0>(Input<t0>)|Filter<Exists(t3) a1>(Input<t1>)|"
		"t1 := t0;t3 := t2;a1 := a0",
		"Proj<a0 s0 Item(Call(h0,Args()),a2,e0)>(Input<t0>)|"
		"Proj<a1 s1 Item(Call(h1,v1),a2,e0)>(Input<t1>)|t1 := t0;a1 := a0;s1 := s0;h1 := h0;v1 := Args()",
		"SortBy<o0>(Filter<Not(Not(p0)) a0>(Input<t0>))|"
		"SortBy<o1>(Filter<p1 a1>(Input<t1>))|t1 := t0;a1 := a0;p1 := p0;o1 := o2;o2 := o0",
		"SortBy<o0>(Proj<a0 s0 Item(Call(h0,Args(Case(p0,n0,n1),v0)),a2,e0)>(Input<t0>))|"
		"SortBy<o1>(Proj<a1 s1 Item(Call(h0,Args(Case(Not(Not(p0)),n0,n1),v0)),a2,e0)>(Input<t1>))|"
		"t1 := t0;a1 := a0;s1 := s0;o1 := o0",
		"Filter<ValueBool(Call(h0,Args(Case(p0,n0,n1),v0))) a0>(Input<t0>)|"
		"Filter<ValueBool(Call(h1,Args(Case(Not(Not(p0)),n0,n1),v1))) a1>(Input<t1>)|"
		"t1 := t0;a1 := a0;h1 := h2;h2 := h0;v1 := v0",
		"Filter<ValueBool(Case(p0,n0,n1)) a0>(Input<t0>)|"
		"Filter<ValueBool(Case(Not(Not(p0)),n0,n1)) a1>(Input<t1>)|t1 := t0;a1 := a0",
		"Proj<a0 s0 Item(Case(p0,n0,n1),a2,e2)>(Input<t0>)|"
		"Proj<a1 s1 Item(Case(Not(Not(p0)),n0,n1),a2,e2)>(Input<t1>)|t1 := t0;a1 := a0;s1 := s0",
		"Proj<a0 s0 e0>(Input<t0>)|Proj<a1 s1 e1>(Input<t1>)|"
		"a1 := a0;s1 := s0;t1 := t0;Item(n0,a2,e2) := e0;BoolValue(p0) := n0;"
		"n1 := BoolValue(p0);e1 := Item(n1,a2,e2)",
		"Proj<a0 s0 e0>(Input<t0>)|Proj<a1 s1 e1>(Input<t1>)|"
		"a1 := a0;s1 := s0;t1 := t0;Item(n0,a2,e2) := e0;n1 := n2;n2 := n0;e1 := Item(n1,a2,e2)",
		"Proj<a0 s0 e0>(Input<t0>)|Proj<a1 s1 e1>(Input<t1>)|"
		"a1 := a0;s1 := s0;t1 := t0;Item(n0,a2,e2) := e0;ScalarEq(n1,n0);e1 := Item(n1,a2,e2)",
		"Proj<a0 s0 Item(BoolValue(Not(Not(p0))),a2,Item(n0,a3,e2))>(Input<t0>)|"
		"Proj<a1 s1 Item(BoolValue(p0),a2,Item(n1,a3,e2))>(Input<t1>)|"
		"t1 := t0;a1 := a0;s1 := s0;n1 := n2;n2 := n0",
		"Proj<a0 s0>(Filter<Not(Not(p0)) a1>(Input<t0>))|"
		"Proj<a2 s1>(Filter<p1 a3>(Input<t1>))|"
		"Eq(t1,t0);Eq(a2,a0);Eq(s1,s0);Eq(a3,a1);p1 := p0",
		"Filter<NotTrue(Not(p0)) a0>(Input<t0>)|Filter<NotTrue(p1) a1>(Input<t1>)|"
		"Eq(t1,t0);Eq(a1,a0);p1 := p0",
		"Filter<Not(Not(p0)) a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);p1 := p0",
		"Filter<p0 a0>(Input<t0>)|Filter<Not(Not(p0)) a1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0)",
		"Filter<And(Not(p0),Not(p1)) a0>(Input<t0>)|"
		"Filter<And(Not(p0),Not(p1)) a1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0)",
		"Filter<Or(Not(Not(p0)),p1) a0>(Input<t0>)|"
		"Filter<Or(p2,p3) a1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);p2 := p0;p3 := p1",
		"Filter<Not(p0) a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);p2 := Not(p0);p1 := p2",
		// Same-side relational captures are shared in the tree; a redundant
		// TableEq(t1,t2) must not be needed to express this repeated input.
		"InSubFilter<a1>(InSubFilter<a0>(Input<t0>,Input<t1>),Input<t1>)|"
			"InSubFilter<a2>(Input<t3>,Input<t4>)|"
			"AttrsEq(a0,a1);AttrsSub(a0,t0);AttrsSub(a1,t0);"
			"t3 := t0;t4 := t1;a2 := a0",
	};
	for (const CHAR *text : valid)
	{
		CDSLRule *rule = Parse(mp, text);
		if (nullptr == rule)
			return GPOS_FAILED;
		CWStringDynamic canonical(mp);
		COstreamString os(&canonical);
		rule->OsPrint(os);
		std::string printed;
		for (ULONG i = 0; i < canonical.Length(); i++)
			printed += (CHAR) canonical.GetBuffer()[i];
		CDSLRule *again = Parse(mp, printed.c_str());
		const BOOL stable = nullptr != again && rule->Pexprdefs()->FHasBindings() &&
			std::string(rule->SzIdentity()) == again->SzIdentity() &&
			FRoundTrips(mp, printed.c_str());
		CRefCount::SafeRelease(again);
		rule->Release();
		if (!stable)
			return GPOS_FAILED;
	}
	// Identical operator/operand pairs need not denote the same definition:
	// the source captures a value while the target constructs another value.
	// Resolve by output identity, never by a reverse operand lookup.
	CDSLRule *sameOperands = Parse(mp,
		"Filter<And(p0,p1) a0>(Input<t0>)|Filter<And(p0,p1) a1>(Input<t1>)|"
		"t1 := t0;a1 := a0");
	if (nullptr == sameOperands)
		return GPOS_FAILED;
	const auto *source = sameOperands->Pexprdefs()->Pdef(
		(*sameOperands->PfragSrc()->PopRoot()->Pdrgpsym())[0]);
	const auto *target = sameOperands->Pexprdefs()->Pdef(
		(*sameOperands->PfragTgt()->PopRoot()->Pdrgpsym())[0]);
	const BOOL distinctDefinitions = nullptr != source && nullptr != target &&
		source != target && source->PsymOutput() != target->PsymOutput() &&
		CDSLExpressionDefinitions::EMatch == source->Binding() &&
		CDSLExpressionDefinitions::EBuild == target->Binding() &&
		EdslexprAnd == source->Edslexpr() && EdslexprAnd == target->Edslexpr() &&
		2 == source->Arity() && 2 == target->Arity() &&
		source->PsymOperand(0) == target->PsymOperand(0) &&
		source->PsymOperand(1) == target->PsymOperand(1);
	sameOperands->Release();
	if (!distinctDefinitions)
		return GPOS_FAILED;

	// Existing policy IDs must survive the inline spelling of these fixtures.
	CDSLRule *eliminate = Parse(mp,
		"Filter<Not(Not(p3)) a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);p1 := p3");
	const BOOL identity = nullptr != eliminate &&
		std::string(eliminate->SzIdentity()) == "42324fdc12011292";
	CRefCount::SafeRelease(eliminate);
	if (!identity)
		return GPOS_FAILED;
	for (const CHAR *text : {
			"Input<t0>|CTEConsumer<t1>|t1 := t0",
			"SortBy<o0>(Input<t0>)|SortBy<o1>(CTEConsumer<t1>)|t1 := t0;o1 := o0",
			"Input<t0>|CTEAnchor(Input<t1>)|t1 := t0",
			"SortBy<o0>(Input<t0>)|SortBy<o1>(CTEAnchor(Input<t1>))|t1 := t0;o1 := o0",
			"Input<t0>|Limit<n0 n1>(Input<t1>)|t1 := t0;ScalarOne(n0)",
			"Input<t0>|Limit<n0 n1>(Input<t1>)|t1 := t0;ScalarOne(n0);ScalarZero(n0);ScalarZero(n1)",
			"Input<t0>|Limit<n0 n1>(Input<t1>)|t1 := t0;n0 := n1;ScalarOne(n0);ScalarZero(n1)"})
	{
		CDSLRule *rule = Parse(mp, text);
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	for (const CHAR *metadata : {"OrderEmpty(o0)", "RankAttrs(a1,r0)",
		"OrderEmpty(o0);OutputAttrs(a1,o0)",
		"OrderEmpty(o0);OutputAttrs(a1,r0);RankAttrs(a1,r0)",
		"OrderEmpty(o0);OutputAttrs(a1,r0);r0 := r1;r1 := r0",
		"OrderEmpty(o0);RankAttrs(a1,r0);r0 := r0",
		"OrderEmpty(o0);RankAttrs(a1,r0);r0 := r1;r1 := r0",
		"OrderEmpty(o0);RankAttrs(a1,r0);AttrsEmpty(a1)"})
	{
		const std::string text = "Input<t0>|RowNumber<a0 o0 r0>(Input<t1>)|"
			"t1 := t0;AttrsEmpty(a0);" + std::string(metadata);
		CDSLRule *rule = Parse(mp, text.c_str());
		if (nullptr != rule) { rule->Release(); return GPOS_FAILED; }
	}
	for (const CHAR *term : {"NotTrue()", "NotTrue(p0,p0)", "NotTrue(a0)",
						   "Not()", "Not(p0,p0)", "And(p0)",
						   "And(p0,p0,p0)", "Not(a0)", "Not(p9)",
						   "Or(p0)", "Or(p0,p0,p0)", "Or(p0,a0)", "Xor(p0,p0)",
						   "Not(Not(p0)", "Not(p0,)", "Not(,p0)"})
	{
		const std::string text = "Filter<p0 a0>(Input<t0>)|Filter<" +
			std::string(term) + " a1>(Input<t1>)|TableEq(t1,t0);AttrsEq(a1,a0)";
		CDSLRule *rule = Parse(mp, text.c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	CDSLRule *wrongSlot = Parse(mp,
		"Filter<p0 a0>(Input<t0>)|Filter<p1 Not(p0)>(Input<t1>)|"
		"TableEq(t1,t0);PredicateEq(p1,p0)");
	if (nullptr != wrongSlot)
	{
		wrongSlot->Release();
		return GPOS_FAILED;
	}
	for (const CHAR *binding : {"o1 := a0", "o1 := o2;o2 := o1"})
	{
		const std::string text =
			"SortBy<o0>(Filter<p0 a0>(Input<t0>))|SortBy<o1>(Filter<Not(Not(p0)) a1>(Input<t1>))|"
			"t1 := t0;a1 := a0;" + std::string(binding);
		CDSLRule *rule = Parse(mp, text.c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	return GPOS_OK;
}

GPOS_RESULT
EresExpressionBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	const std::string partition =
		"Filter<p0 a2 a3>(InnerJoin<p1 a0 a1>(Input<t0>,Input<t1>))|"
		"Filter<p3 a6 a7>(InnerJoin<p2 a4 a5>(Input<t2>,Input<t3>))|"
		"t2 := t0;t3 := t1;";
	{
		const auto text = partition + "p4 := And(p0,p1);PredicateDomainSplit(p4,p2,p3,a4,a5,a6,a7,t0,t1)";
		CAutoRef<CDSLRule> rule(Parse(mp, text.c_str()));
		GPOS_UNITTEST_ASSERT(rule.Value());
		const auto *split = (*rule->Pdrgpcon())[0];
		for (ULONG i = 1; i <= 6; ++i)
			GPOS_UNITTEST_ASSERT(rule->BindingSource((*split->Pdrgpsym())[i]).definition == split);
		GPOS_UNITTEST_ASSERT(!rule->BindingSource((*split->Pdrgpsym())[7]).definition);
	}
	{
		CAutoRef<CDSLRule> rule(Parse(mp,
			"Filter<p0 a0>(Input<t0>)|Limit<n0 n1>(Filter<p1 a1>(Input<t1>))|"
			"t1 := t0;p1 := p0;a1 := a0;ScalarOne(n0);ScalarZero(n1);ErrorFree(p1)"));
		GPOS_UNITTEST_ASSERT(rule.Value());
		const auto *limit = rule->PfragTgt()->PopRoot();
		for (ULONG i = 0; i < 2; ++i)
		{
			const auto source = rule->BindingSource((*limit->Pdrgpsym())[i]);
			GPOS_UNITTEST_ASSERT(!source.invalid && source.definition &&
				source.definition->Edslcon() == (i == 0 ? EdslconScalarOne : EdslconScalarZero));
		}
		const auto *filter = rule->PfragSrc()->PopRoot()->Pdrgpsym();
		GPOS_UNITTEST_ASSERT(rule->BindingSource((*filter)[0]).requiresErrorFree);
		GPOS_UNITTEST_ASSERT(!rule->BindingSource((*filter)[1]).requiresErrorFree);
	}
	for (const CHAR *invalid : {
		"p4 := And(p2,p1);PredicateDomainSplit(p4,p2,p3,a4,a5,a6,a7,t0,t1)",
		"p4 := And(p0,p1);PredicateDomainSplit(p4,p2,p3,a4,a5,a6,a7,t0,t9)",
		"p4 := And(p0,p1);PredicateDomainSplit(p4,p2,p3,a4,a5,a6,a7,t0,p1)",
		"p4 := And(p0,p1);PredicateDomainSplit(p4,p2,p3,a4,a5,a6,a6,t0,t1)",
		"p4 := And(p0,p1);PredicateDomainSplit(p4,p2,p3,a4,a5,a6,a7,t0,t1);p2 := p0",
		"p4 := And(p0,p1);PredicateDomainSplit(p4,p2,p3,a4,a5,a6,a7,t0,t1);AttrsEmpty(a4)",
		"p4 := And(p0,p1);PredicateDomainSplit(p4,p0,p3,a4,a5,a6,a7,t0,t1)"})
	{
		CDSLRule *rule = Parse(mp, (partition + invalid).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	const std::string concat = "Compute<e0 a0 s0>(Compute<e1 a1 s1>(Input<t0>))|"
		"Compute<e2 a2 s2>(Input<t1>)|t1 := t0;AttrsUnion(a2,a0,a1);SchemaUnion(s2,s0,s1);";
	// A legacy list definition cannot supply an unrelated predicate or override a typed producer.
	for (const char *target : {
		"Filter<p0 a3>(Compute<e2 a2 s2>(Input<t1>))|t1 := t0;ExprConcat(e2,e0,e1)",
		"Compute<e2 a2 s2>(Input<t1>)|t1 := t0;ExprConcat(e2,e0,e1);e2 := e1;"
		"AttrsUnion(a2,a0,a1);AttrsUnion(s2,s0,s1)",
		"Compute<e3 a3 s3>(Compute<e2 a2 s2>(Input<t1>))|t1 := t0;ExprSplit(e2,e3,e0,e1)"})
	{
		const auto text = std::string("Compute<e0 a0 s0>(Compute<e1 a1 s1>(Input<t0>))|") + target;
		CAutoRef<CDSLRule> rule(Parse(mp, text.c_str()));
		if (rule.Value()) return GPOS_FAILED;
	}
	const std::string nulls = "Proj<a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|t1 := t0;";
	for (const CHAR *invalid : {"ExprNulls(a0) := e1", "e1 := ExprNulls(t0)",
		"e1 := ExprNulls(a0,a1)", "e1 := ExprNulls(a1);OutputAttrs(a1,e1)",
		"e1 := ExprNulls(a0);OutputAttrs(a1,s0)"})
	{
		CDSLRule *rule = Parse(mp, (nulls + invalid).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	for (const CHAR *binding : {"ExprConcat(e0,e1) := e2", "e2 := ExprConcat(e0,e2)",
		"e2 := ExprConcat(e0,e9)", "e2 := ExprConcat(a0,e1)", "e2 := ExprConcat(e0)",
		"e2 := ExprConcat(e0,e1);e2 := e0"})
	{
		CDSLRule *rule = Parse(mp, (concat + binding).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	// References preserve every declared type, including frame boundaries;
	// no operator-specific whitelist belongs in the shared definition graph.
	for (ULONG output = 0; output < EdslsymSentinel; ++output)
	{
		for (ULONG input = 0; input < EdslsymSentinel; ++input)
		{
			CDSLConstraintArray *constraints = GPOS_NEW(mp) CDSLConstraintArray(mp);
			CDSLSymbolArray *symbols = GPOS_NEW(mp) CDSLSymbolArray(mp);
			symbols->Append(GPOS_NEW(mp) CDSLSymbol(mp,
				static_cast<EDslSymbolKind>(output), "target", 0, EdslsideTarget));
			symbols->Append(GPOS_NEW(mp) CDSLSymbol(mp,
				static_cast<EDslSymbolKind>(input), "source", 1, EdslsideSource));
			BOOL valid;
			{
				CDSLExpressionDefinitions definitions(mp, constraints);
				valid = definitions.FAppendBinding(mp, EdslexprRef,
					CDSLExpressionDefinitions::EBuild, symbols) == (output == input);
			}
			symbols->Release();
			constraints->Release();
			if (!valid)
				return GPOS_FAILED;
		}
	}
	const std::string projection =
		"Proj<a0 s0 Item(Column(a3),a4,Item())>(Input<t0>)|"
		"Proj<a1 s1 Item(Column(a5),a4,Item())>(Input<t1>)|t1 := t0;";
	for (const CHAR *clauses : {
		"a1 := a6;a6 := a0;AttrsUnion(a5,a1,a3);SchemaFromAttrs(s1,a5)",
		"SchemaFromAttrs(s1,a5);AttrsUnion(a5,a1,a3);a6 := a0;a1 := a6",
		"a1 := a0;a5 := a3;s1 := s0;AttrsUnion(a0,a3,a4)",
		"AttrsUnion(a1,a0,a3);AttrsUnion(a1,a0,a4);AttrsEq(a1,a0);a5 := a3;s1 := s0",
		"AttrsEmpty(a1);a5 := a3;SchemaUnion(s1,s0,a4)",
		"a1 := a0;a5 := a3;s1 := s0;AttrsNonEmpty(a5)",
		"AttrsNonEmpty(a5);a1 := a0;OutputAttrs(a5,t0);s1 := s0",
		"a1 := a0;a5 := a3;s1 := s0;AttrsNonEmpty(a7);a7 := a6;OutputAttrs(a6,t0)",
		"OutputAttrs(a6,t0);a7 := a6;AttrsNonEmpty(a7);a1 := a0;a5 := a3;s1 := s0",
		"OutputAttrs(a1,t0);AttrsIntersect(a5,a3,t0);SchemaFromAttrs(s1,a1)"})
	{
		CDSLRule *rule = Parse(mp, (projection + clauses).c_str());
		if (nullptr == rule)
		{
			GPOS_TRACE_FORMAT("Rejected column binding: %s", clauses);
			return GPOS_FAILED;
		}
		rule->Release();
	}
	for (const CHAR *clauses : {
		"AttrsUnion(a1,a5,a0);AttrsUnion(a5,a1,a3)",
		"a1 := a5;AttrsUnion(a5,a1,a3)",
		"a1 := a0;a5 := a9;AttrsUnion(a9,a9,a0)",
		"AttrsUnion(a1,a0,a3);AttrsUnion(a1,a3,a0);a5 := a3",
		"a1 := a0;AttrsUnion(a1,a0,a3);a5 := a3",
		"a1 := a0;Eq(a5,a1)", "a1 := a0;AttrsSub(a5,a0)",
		"a1 := a0;a5 := a3;AttrsSub(a0,a9)",
		"a1 := a0;AttrsUnion(a5,a6,a3);AttrsUnion(a6,a5,a3)",
		"a1 := a0;a5 := a3;a7 := a6;OutputAttrs(a6,t9);AttrsNonEmpty(a7)",
		"a1 := a0;a5 := a3;a7 := a6;OutputAttrs(a6,t0);SchemaFromAttrs(a6,a0)",
		"a1 := a0;a5 := a3;a7 := a6;AttrsUnion(a6,a7,a0);AttrsNonEmpty(a7)",
		"a1 := a0;ErrorFree(a5)", "a1 := a0;AttrsNonEmpty(a5)"})
	{
		CDSLRule *rule = Parse(mp, (projection + "s1 := s0;" + clauses).c_str());
		const BOOL rejected = nullptr == rule;
		CRefCount::SafeRelease(rule);
		if (!rejected)
		{
			GPOS_TRACE_FORMAT("Accepted invalid column binding: %s", clauses);
			return GPOS_FAILED;
		}
	}
	const std::string tree =
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|";
	const std::string aliases = "TableEq(t1,t0);AttrsEq(a1,a0);";
	for (const CHAR *legacy : {"PredicateExists(p0,t2)", "PredicateNotExists(p0,t2)",
		"PredicateScalarSubquery(p0,p1,a1,a2,a3,t2)"})
	{
		CDSLRule *rule = Parse(mp, (tree + aliases + "p1 := p0;" + legacy).c_str());
		const BOOL rejected = nullptr == rule;
		CRefCount::SafeRelease(rule);
		GPOS_UNITTEST_ASSERT(rejected);
	}
	const CHAR *valid[] = {
		"p1 := p0;ErrorFree(p1)",
		"p1 := Not(p0);Deterministic(p1)",
		"Deterministic(p1);p1 := Not(p0)",
		"p1 := p0;AttrsNonEmpty(a0)",
		"p1 := p0;AttrsNonEmpty(a1)",
		"p1 := p0;AttrsNonEmpty(a3);a3 := a2;OutputAttrs(a2,t0)",
		"Exists(t2) := p0;p1 := Exists(t2)",
		"Exists(t2) := p0;t3 := t2;p1 := Exists(t3)",
		"NullSafeEq(a2,a3) := p0;p1 := NullSafeEq(a2,a3)",
		"NullSafeEq(a1,a3) := p0;p1 := p0",
		"a8 := a2;a9 := a3;NullSafeEq(a2,a3) := p0;p1 := NullSafeEq(a8,a9)",
		"a8 := a9;a9 := a2;NullSafeEq(a2,a3) := p0;p1 := NullSafeEq(a8,a3)",
		"NullSafeEq(p8,p9) := p0;p1 := NullSafeEq(p8,p9)",
		"p1 := NotTrue(p0)",
		"NotTrue(p2) := p0;p1 := NotTrue(p2)",
		"Not(p2) := p0;Not(p3) := p2;p1 := p3",
		"p1 := p3;Not(p3) := p2;Not(p2) := p0",
		"p1 := Not(p2);p2 := Not(p0)",
		"p1 := p0",
		"Not(p2) := p0;PredicateEq(p1,p2)",
		"p1 := And(p0,p0)",
		"And(p2,p3) := p0;p1 := And(p2,p3)",
		"p1 := And(p2,p3);p3 := Not(p0);p2 := Not(p0)",
		"Not(p2) := p0;And(p3,p4) := p2;p1 := Not(p2)",
		"And(p2,p3) := p0;p1 := And(p2,p3);PredicateEq(p2,p3)",
		"Not(p2) := p0;p1 := p2;ErrorFree(p2);Deterministic(p2)",
		"Not(p2) := p0;p1 := p2;AttrsSub(a0,t0);Unique(t0,a0)",
		"p1 := p0;PredicateFalse(p0)",
		"p1 := p0;PredicateNullRejecting(p1,a2);OutputAttrs(a2,t0)",
	};
	for (const CHAR *bindings : valid)
	{
		CDSLRule *rule = Parse(mp, (tree + aliases + bindings).c_str());
		if (nullptr == rule || !rule->Pexprdefs()->FHasBindings())
		{
			CRefCount::SafeRelease(rule);
			return GPOS_FAILED;
		}
		CWStringDynamic canonical(mp);
		COstreamString os(&canonical);
		rule->OsPrint(os);
		std::string printed;
		for (ULONG i = 0; i < canonical.Length(); i++)
			printed += (CHAR) canonical.GetBuffer()[i];
		CDSLRule *again = Parse(mp, printed.c_str());
		const BOOL stable =
			nullptr != again &&
			std::string(rule->SzIdentity()) == again->SzIdentity() &&
			FRoundTrips(mp, printed.c_str());
		CRefCount::SafeRelease(again);
		rule->Release();
		if (!stable)
			return GPOS_FAILED;
	}
	const CHAR *invalid[] = {
		"p1 := Ref(p0)",
		"p1 := not(p0)",
		"p1 := PredicateExists(t0)",
		"p1 := Any(p0,a0,t0)",
		"p1 := All(p0,a0,t0)",
		"Any(c0,v0,a8,t2) := p0;p1 := Any(c0,v0,t2)",
		"Any(c0,v0,a8,t2) := p0;p1 := Any(c0,v0)",
		"All(c0,v0,a8,t2) := p0;p1 := All(c0,v0,t2,t2)",
		"Any(c0,v0,a8,t2) := p0;p1 := All(c0,t2,a8,v0)",
		"p1 := Exists(p0)",
		"p1 := Exists()",
		"p1 := Exists(t0,t0)",
		"p1 := Exists(t8)",
		"NullSafeEq(a2,a3) := p0;p1 := NullSafeEq(p0,a3)",
		"NullSafeEq(a2) := p0;p1 := p0",
		"NullSafeEq(a2,a3,a4) := p0;p1 := p0",
		"p1 := NullSafeEq(a8,a9)",
		"NullSafeEq(a2,a3) := p0;p1 := NullSafeEq(a8,a3);a8 := p0",
		"NullSafeEq(a2,a3) := p0;p1 := NullSafeEq(a8,a3);a8 := a9;a9 := a8",
		"NullSafeEq(a1,a3) := p0;p1 := p0;a1 := a0",
		"p1 := Not(p1)",
		"p1 := p2;p2 := p1",
		"p1 := p9",
		"p1 := p0;p1 := Not(p0)",
		"p0 := p1;p1 := p0",
		"Not(p2) := p9;p1 := p2",
		"Not(p2) := p0;Not(p0) := p2;p1 := p2",
		"Not(p1) := p0;p1 := p0",
		"Not(p2) := p1;p1 := p0",
		"p1 := Not(a0)",
		"p1 := Not(p0,p0)",
		"p1 := And(p0)",
		"p1 := And(p0,p0,p0)",
		"p1 := And(p0,a0)",
		"p1 := And(p0,p9)",
		"p1 := And(p0,p2);p2 := Not(p1)",
		"And(p2,p0) := p0;p1 := p2",
		"And(p2,p3) := p0;Not(p0) := p3;p1 := p2",
		"p1 := Not(Not(p0))",
		"p1 := p0;PredicateEq(p1,p0)",
		"p1 := p0;PredicateFalse(p1)",
		"p1 := p0;PredicateNotTrue(p2,p0)",
		"p1 := p0;AttrsEq(a1,t0)",
		"p1 := p0;AttrsNonEmpty(a9)",
		"p1 := p0;PredicateNullRejecting(p1,a9)",
		"p1 := p0;PredicateNullRejecting(p9,a0)",
		"Not(p2) := p3;p1 := p0;PredicateEq(p2,p0)",
		"Not(p2) := p0;p1 := p0;PredicateAnd(p3,p0,p2)",
	};
	for (const CHAR *bindings : invalid)
	{
		CDSLRule *rule = Parse(mp, (tree + aliases + bindings).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	const std::string window =
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|"
		"t1 := t0;a1 := a0;o1 := o0;";
	for (const CHAR *bindings : {
		"m1 := m0;w1 := a0", "m1 := m0;w1 := missing",
		"m1 := m0;w1 := w2;w2 := w1", "m1 := m0;w1 := w0;w1 := w0",
		"w1 := w0;m1 := o0", "w1 := w0;m1 := missing",
		"w1 := w0;m1 := m2;m2 := m1", "w1 := w0;m1 := m0;m0 := m1"})
	{
		CDSLRule *rule = Parse(mp, (window + bindings).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	const std::string project =
		"Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|";
	const std::string select =
		"Proj<a0 s0 e0>(Input<t0>)|Proj<a1 s1 e1>(Input<t1>)|";
	for (const CHAR *bindings : {
		"Item(n0,a2,e2) := e0;Column() := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Column(a3,a3) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Column(t0) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Column(a3) := n0;n1 := Column(e2);e1 := Item(n1,a2,e2)",
		"Item(n0,a2,e2) := e0;Column(a3) := n0;n1 := Column(a9);e1 := Item(n1,a2,e2)",
		"Item(n0,a2,e2) := e0;Subquery(a3) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Subquery(a3,t0,t0) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Subquery(t0,a3) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Subquery(a3,t2) := n0;n1 := Subquery(a3,a3);e1 := Item(n1,a2,e2)",
		"Item(n0,a2,e2) := e0;Subquery(a3,t2) := n0;n1 := Subquery(a3,t9);e1 := Item(n1,a2,e2)",
		"Item(n0,a2,e2) := e0;Call(h0,v0) := n0;Args(n1) := v0;e1 := e0",
		"Item(n0,a2,e2) := e0;Call(n0,v0) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Call(h0,e2) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Call(h0,v0) := n0;ErrorFree(h0);e1 := e0",
		"Item(n0,a2,e2) := e0;Call(h0,v0) := n0;Eq(h0,h0);e1 := e0",
		"Item(n0,a2,e2) := e0;Call(h0,v0) := n0;n1 := Call(h1,v0);e1 := Item(n1,a2,e2)",
		"Item(n0,a2,e2) := e0;Call(h0,v0) := n0;Args(n1,v0) := v0;e1 := e0",
		"Item(n0,a2,e2) := e0;BoolValue(p0) := n0;p1 := Not();e1 := e0",
		"Item(n0,a2) := e0;e1 := e0",
		"Item(n0,a2,e2) := e0;n1 := BoolValue(ValueBool(a2));e1 := Item(n1,a2,e2)",
		"Item(n0,a2,e2) := e0;ValueBool(n0,n0) := p0;e1 := e0",
		"Item(n0,a2,e2) := e0;Case(p0,n1) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Case(p0,p0,n1) := n0;e1 := e0",
		"Item(n0,a2,e2) := e0;Case(n1,n1,n2) := n0;e1 := e0",
		"Item(n0,a2,e2,n1) := e0;e1 := e0",
		"BoolValue(p0) := e0;e1 := e0",
		"Item(n0,a2,e2) := e0;e1 := Item(a2,n0,e2)",
		"Item(n0,a2,e2) := e0;e1 := Item(n0,a2,e1)",
		"Item(n0,a2,e2) := e0;n1 := BoolValue(n0);e1 := Item(n1,a2,e2)"})
	{
		CDSLRule *rule = Parse(mp, (select + "a1 := a0;s1 := s0;t1 := t0;" + bindings).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	if (!FRoundTrips(mp, (select + "a1 := a0;s1 := s0;t1 := t0;e1 := e2;e2 := e0").c_str()))
		return GPOS_FAILED;
	if (!FRoundTrips(mp, (select + "ExprListEq(e1,e0);a1 := a0;s1 := s0;t1 := t0").c_str()))
		return GPOS_FAILED;
	for (const CHAR *refs : {
		"a1 := a0;s1 := s0;t1 := t0;e1 := s0",
		"a1 := a0;s1 := s0;t1 := t0;e1 := e2;e2 := e1",
		"a1 := a0;s1 := s0;t1 := t0;e1 := e9",
		"a1 := a0;s1 := s0;t1 := t0;e1 := e0;Eq(e1,e0)",
		"Eq(a1,a0);Eq(s1,s0);Eq(t1,t0);Eq(e1,e0)"})
	{
		CDSLRule *rule = Parse(mp, (select + refs).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	if (!FRoundTrips(mp, (project + "a1 := a0;s1 := s2;s2 := s0;t1 := t2;t2 := t0").c_str()))
		return GPOS_FAILED;
	for (const CHAR *refs : {
		"a1 := a0;s1 := t0;t1 := t0",
		"a1 := a0;s1 := s2;s2 := s1;t1 := t0",
		"a1 := a0;s1 := s0;t1 := t9",
		"a1 := a0;s1 := s0;t0 := t1;t1 := t0",
		"a1 := a0;s1 := s0;t1 := t0;Eq(s1,s0)"})
	{
		CDSLRule *rule = Parse(mp, (project + refs).c_str());
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	return GPOS_OK;
}
GPOS_RESULT
EresExpressionListBindings()
{
	CAutoMemoryPool amp;
	auto *mp = amp.Pmp();
	const CHAR *sources[] = {
		"Filter<p0 a0>(Input<t0>)", "Compute<e0 a0 s0>(Input<t0>)",
		"Agg<a0 a1 a9 f0 s0 p0>(Input<t0>)", "WindowRows<a0 o0 w0>(Input<t0>)"};
	const CHAR *targets[] = {
		"Filter<p1 a1>", "Compute<e1 a1 s1>",
		"Agg<a2 a3 a10 f1 s1 p1>", "WindowRows<a1 o1 w1>"};
	const CHAR *inputs[] = {"p0", "e0", "f0", "w0"};
	const CHAR *outputs[] = {"p1", "e1", "f1", "w1"};
	const CHAR *metadata[] = {"a1 := ScalarDeps(p1)",
		"s1 := s0;a1 := ScalarDeps(e1)",
		"a2 := a0;a10 := a9;s1 := s0;p1 := p0;FuncAttrs(a3,f1)", "a1 := a0;o1 := o0"};
	const CHAR *captures[] = {"Subquery(a4,t2) := n0;a5 := a4",
		"BoolValue(p2) := n0;Exists(t2) := p2",
		"BoolValue(p2) := n0;Not(p3) := p2;Exists(t2) := p3",
		"BoolValue(p2) := n0;Any(c0,v0,a4,t2) := p2",
		"BoolValue(p2) := n0;All(c0,v0,a4,t2) := p2"};
	for (ULONG i = 0; i < GPOS_ARRAY_SIZE(sources); ++i)
		for (const CHAR *capture : captures)
		{
			const std::string prefix = std::string(sources[i]) + "|" + targets[i] +
				"(Bind<n2 a5>(Input<t1>))|t1 := t0;" + metadata[i] + ";";
			const std::string capture_prefix = "Context(n0) := ";
			const std::string build = std::string(capture) + ";n2 := n0;n1 := Column(a5);" +
				outputs[i] + " := Context(" + inputs[i] + ",n1)";
			// Definition order is independent of dependency order in the rule text.
			for (const std::string &bindings : {
				capture_prefix + inputs[i] + ";" + build,
				build + ";" + capture_prefix + inputs[i]})
			{
				const std::string text = prefix + bindings;
				auto *rule = Parse(mp, text.c_str());
				if (nullptr == rule) return GPOS_FAILED;
				const auto *bind = (*rule->PfragTgt()->PopRoot())[0];
				GPOS_UNITTEST_ASSERT(rule->BindingSource((*bind->Pdrgpsym())[1]).bind == bind);
				CWStringDynamic canonical(mp);
				COstreamString os(&canonical);
				rule->OsPrint(os);
				rule->Release();
				std::string printed;
				for (ULONG j = 0; j < canonical.Length(); ++j)
					printed += (CHAR) canonical.GetBuffer()[j];
				if (!FRoundTrips(mp, printed.c_str()))
				{
					CWStringConst message(mp, text.c_str());
					GPOS_TRACE(message.GetBuffer());
					return GPOS_FAILED;
				}
			}
			// Captures must stay source-rooted, typed and acyclic.
			for (const CHAR *unrooted : {outputs[i], "e99", "t0"})
			{
				auto *bad = Parse(mp, (prefix + capture_prefix + unrooted + ";" + build).c_str());
				if (nullptr != bad) { bad->Release(); return GPOS_FAILED; }
			}
		}
	return GPOS_OK;
}

}  // namespace

GPOS_RESULT
CDSLParserTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresOpTraversal),
		GPOS_UNITTEST_FUNC(EresVersionedLibrary),
		GPOS_UNITTEST_FUNC(EresSurfaceEquality),
		GPOS_UNITTEST_FUNC(EresInlineExpressions),
		GPOS_UNITTEST_FUNC(EresExpressionBindings),
		GPOS_UNITTEST_FUNC(EresExpressionListBindings),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_RoundTrip),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_SymbolArity),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_Aliases),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_AggFunctions),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_SymbolNamespace),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_Constraints),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_Whitespace),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_Loader),
		GPOS_UNITTEST_FUNC(CDSLParserTest::EresUnittest_Errors),
	};
	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

//---------------------------------------------------------------------------
// Aggregate operator suffixes carry the WeTune function kind. COUNT alone may
// carry '*', which maps to COUNT(DISTINCT ...).
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_AggFunctions()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	struct
	{
		const CHAR *dsl;
		EDslAggFuncKind kind;
		BOOL distinct;
	} rg[] = {
		{"Agg_sum<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)",
		 EdslaggfuncSum, false},
		{"Agg_average<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)",
		 EdslaggfuncAverage, false},
		{"Agg_count*<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)",
		 EdslaggfuncCount, true},
		{"Agg_max<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)",
		 EdslaggfuncMax, false},
		{"Agg_min<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)",
		 EdslaggfuncMin, false},
	};

	for (ULONG ul = 0; ul < GPOS_ARRAY_SIZE(rg); ul++)
	{
		CDSLRule *prule = Parse(mp, rg[ul].dsl);
		if (nullptr == prule)
		{
			return GPOS_FAILED;
		}
		CDSLOp *pop = prule->PfragSrc()->PopRoot();
		BOOL fOk = EdslopAgg == pop->Edslop() &&
				   rg[ul].kind == pop->Edslaggfunc() &&
				   rg[ul].distinct == pop->FDistinct();
		prule->Release();
		if (!fOk || !FRoundTrips(mp, rg[ul].dsl))
		{
			return GPOS_FAILED;
		}
	}

	CDSLRule *bad = Parse(
		mp,
		"Agg_sum*<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	return GPOS_OK;
}

//---------------------------------------------------------------------------
// Round-trip: parse -> OsPrint reproduces the canonical input, for one real
// proven rule per operator family. These are already canonical (no aliases, no
// stray spaces) so print == input.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_RoundTrip()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	const CHAR *rgsz[] = {
		"Limit<n0 n1>(Limit<n2 n3>(Input<t0>))|Limit<n4 n5>(Input<t1>)|"
		"TableEq(t1,t0);SliceCompose(n0,n1,n2,n3,n4,n5)",
		// Proj*/Unique
		"Proj*<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|AttrsSub(a0,t0);"
		"Unique(t0,a0);TableEq(t1,t0);AttrsEq(a1,a0);SchemaEq(s1,s0)",
		// Filter (pred first) + Sort
		"Filter<p0 a1>(SortAsc<a0>(Input<t0>))|SortAsc<a3>(Filter<p1 a2>"
		"(Input<t1>))|AttrsSub(a0,t0);TableEq(t1,t0);AttrsEq(a2,a1);"
		"AttrsEq(a3,a0);PredicateEq(p1,p0)",
		// LeftJoin/InnerJoin + Reference
		"LeftJoin<a0 a1>(Input<t0>,Input<t1>)|InnerJoin<a2 a3>(Input<t2>,"
		"Input<t3>)|AttrsSub(a0,t0);Reference(t0,a0,t1,a1);TableEq(t2,t0);"
		"TableEq(t3,t1);AttrsEq(a2,a0);AttrsEq(a3,a1)",
		// Extended Join output binding remains optional and round-trips exactly.
		"InnerJoin<a0 a1 a2 s0>(Input<t0>,Input<t1>)|InnerJoin<a3 a4 a5 "
		"s1>(Input<t2>,Input<t3>)|TableEq(t2,t1);TableEq(t3,t0);"
		"AttrsEq(a3,a1);AttrsEq(a4,a0);AttrsEq(a5,a2);SchemaEq(s1,s0)",
		// Join residual predicates bind the expression and dependencies by side.
		"InnerJoin<a0 a1 p0 a2 a3>(Input<t0>,Input<t1>)|InnerJoin<a4 a5 "
		"p1 a6 a7>(Input<t2>,Input<t3>)|AttrsSub(a0,t0);AttrsSub(a1,t1);"
		"AttrsSub(a2,t0);AttrsSub(a3,t1);TableEq(t2,t0);TableEq(t3,t1);"
		"AttrsEq(a4,a0);AttrsEq(a5,a1);PredicateEq(p1,p0);AttrsEq(a6,a2);"
		"AttrsEq(a7,a3)",
		// Output and residual bindings compose without changing their order.
		"InnerJoin<a0 a1 a2 s0 p0 a3 a4>(Input<t0>,Input<t1>)|"
		"InnerJoin<a5 a6 a7 s1 p1 a8 a9>(Input<t2>,Input<t3>)|"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a3,t0);AttrsSub(a4,t1);"
		"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a5,a0);AttrsEq(a6,a1);"
		"AttrsEq(a7,a2);SchemaEq(s1,s0);PredicateEq(p1,p0);AttrsEq(a8,a3);"
		"AttrsEq(a9,a4)",
		"FullJoin<a0 a1 a2 s0 p0 a3 a4>(Input<t0>,Input<t1>)|"
		"FullJoin<a5 a6 a7 s1 p1 a8 a9>(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a5,a0);AttrsEq(a6,a1);"
		"AttrsEq(a7,a2);SchemaEq(s1,s0);PredicateEq(p1,p0);AttrsEq(a8,a3);"
		"AttrsEq(a9,a4)",
		// Explicit SemiJoin binds its complete predicate and exact dependencies.
		"SemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|SemiJoin<p1 a2 a3>"
		"(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		"PredicateEq(p1,p0);AttrsEq(a2,a0);AttrsEq(a3,a1)",
		// Existing MONSOON corpus form (fewshot_curated.txt): bare Agg with five
		// symbols groupBy, aggAttrs, func, schema, having.
		"Exists(Proj<a0 s0>(Input<t0>),Agg<a1 a2 f0 s1 p0>(Input<t1>))|"
		"Exists(Proj<a3 s2>(Input<t2>),Agg<a4 a5 f1 s3 p1>(Input<t3>))|"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);AttrsSub(a2,t1);TableEq(t2,t0);"
		"TableEq(t3,t1);AttrsEq(a3,a0);AttrsEq(a4,a1);AttrsEq(a5,a2);"
		"PredicateEq(p1,p0);SchemaEq(s2,s0);SchemaEq(s3,s1);FuncEq(f1,f0)",
		// Negated existential subquery remains distinct from positive Exists.
		"NotExists(Input<t0>,Proj*<a0 s0>(Input<t1>))|NotExists(Input<t2>,"
		"Proj<a1 s1>(Input<t3>))|AttrsSub(a0,t1);TableEq(t2,t0);"
		"TableEq(t3,t1);AttrsEq(a1,a0);SchemaEq(s1,s0)",
		// Quantified predicates are first-class and are not equality-specific.
		"Any<p0 a0>(Input<t0>,Input<t1>)|All<p1 a1>(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1);PredicateEq(p1,p0);AttrsEq(a1,a0)",
		// InSubFilter + Limit + Input-only target
		"InSubFilter<a1>(Input<t0>,Proj<a0 s0>(Input<t1>))|Limit<n0 n1>"
		"(Input<t2>)|TableEq(t2,t0);ScalarEq(n0,n1)",
		// Extended InSub binds both equality keys and an exact residual predicate.
		"InSubFilter<a0 a1 p0 a2 a3>(Input<t0>,Input<t1>)|InnerJoin<a4 "
		"a5 p1 a6 a7>(Input<t2>,Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);"
		"AttrsEq(a4,a0);AttrsEq(a5,a1);PredicateEq(p1,p0);AttrsEq(a6,a2);"
		"AttrsEq(a7,a3)",
		// Extended Union output binding remains optional and round-trips exactly.
		"Union*<a0 s0>(Input<t0>,Input<t1>)|Union<a1 s1>(Input<t2>,"
		"Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a1,a0);"
		"SchemaEq(s1,s0)",
		// Remaining SQL set operators share the same ordered row binding.
		"Intersect*<a0 s0>(Input<t0>,Input<t1>)|Intersect*<a1 s1>(Input<t2>,"
		"Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a1,a0);"
		"SchemaEq(s1,s0)",
		"Intersect*<a0 s0 a1 a2>(Input<t0>,Input<t1>)|"
		"InnerJoin<p0 a4 a5>(Input<t2>,Input<t3>)|"
		"AttrsSub(a1,t0);AttrsSub(a2,t1);TableEq(t2,t0);TableEq(t3,t1);"
		"AttrsEq(a4,a1);AttrsEq(a5,a2);PredicateNullSafeEq(p0,a4,a5)",
		"Except<a0 s0>(Input<t0>,Input<t1>)|Except<a1 s1>(Input<t2>,"
		"Input<t3>)|TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a1,a0);"
		"SchemaEq(s1,s0)",
		// Expression-safety constraints used by proved scalar substitutions.
		"Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|TableEq(t1,t0);"
		"AttrsEq(a1,a0);SchemaEq(s1,s0);ErrorFree(a0);Deterministic(a0)",
		// Explicit ORCA ComputeScalar/LET expression-list capture.
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
		"TableEq(t1,t0);ExprListEq(e1,e0);AttrsEq(a1,a0);SchemaEq(s1,s0);"
		"ErrorFree(e0);Deterministic(e0)",
		// Generic expression-list composition for independent LET layers.
		"Compute<e0 a0 s0>(Compute<e1 a1 s1>(Input<t0>))|Compute<e2 a2 "
		"s2>(Input<t1>)|TableEq(t1,t0);DepsDisjoint(e0,s1);"
		"ExprConcat(e2,e0,e1)",
		// Typed NULL expressions define both the scalar list and fresh output attrs.
		"Proj<a0 s0>(Input<t0>)|Compute<e0 a1 s1>(Input<t1>)|"
		"TableEq(t1,t0);ExprNulls(e0,a0,a2);AttrsEmpty(a1);"
		"SchemaFromAttrs(s1,a2)",
		"Input<t0>|Union<a0 s0>(Input<t1>,Input<t2>)|"
		"TableEq(t1,t0);TableEq(t2,t0);OutputAttrs(a0,t0);"
		"SchemaFromAttrs(s0,a0);TableShared(t1,t2)",
		// Partial layer normalization keeps dependent expressions as a residual.
		"Compute<e0 a0 s0>(Compute<e1 a1 s1>(Input<t0>))|Compute<e3 a3 "
		"s3>(Compute<e2 a2 s2>(Input<t1>))|TableEq(t1,t0);"
		"ExprSplit(e2,e3,e0,e1)",
		// Predicate composition is explicit and target predicates can be derived.
		"SemiApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3>(Input<t1>))|"
		"SemiJoin<p2 a4 a5>(Input<t2>,Input<t3>)|TableEq(t2,t0);"
		"TableEq(t3,t1);PredicateAnd(p2,p0,p1);AttrsEq(a4,a0);"
		"AttrsEq(a5,a1)",
		// Aggregate decorrelation composes target grouping/schema constructors
		// with the reusable equality-only correlation contract.
		"SemiApply<p0 a0 a1 a2>(Input<t0>,Agg<a3 a4 f0 s0 p1>(Filter<p2 "
		"a5 a6>(Input<t1>)))|SemiJoin<p3 a7 a8>(Input<t2>,Agg<a9 a10 f1 "
		"s1 p4>(Input<t3>))|TableEq(t2,t0);TableEq(t3,t1);"
		"PredicateAnd(p3,p0,p2);AttrsEq(a2,a6);AttrsUnion(a7,a0,a6);"
		"AttrsUnion(a8,a1,a5);AttrsUnion(a9,a3,a5);AttrsEq(a10,a4);"
		"FuncEq(f1,f0);SchemaUnion(s1,s0,a5);PredicateEq(p4,p1);"
		"CorrelationEquality(p2,a5,a6);AttrsNonEmpty(a5)",
		// Window metadata uses the same positional vocabulary as WeTune. The
		// default-frame and explicit-frame spellings remain distinct in the IR.
		"WindowRows<a0 o0 w0>(Input<t0>)|WindowRows<a1 o1 w1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);WindowEq(w1,w0);"
		"ErrorFree(w0)",
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);FrameEq(m1,m0);"
		"WindowEq(w1,w0);CumulativeFrame(m0);ErrorFree(w0)",
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);FrameEq(m1,m0);"
		"WindowEq(w1,w0);FullPartitionFrame(m0);ErrorFree(w0)",
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);FrameEq(m1,m0);"
		"WindowEq(w1,w0);BoundedRowsFrame(m0,n0,n1);ErrorFree(w0)",
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);FrameEq(m1,m0);"
		"WindowEq(w1,w0);RowsFrame(m0,b0,b1);ErrorFree(w0)",
		// Window items are scalar-expression sequences and therefore share the
		// same Context/Bind composition as Compute and aggregate functions.
		"WindowRows<a0 o0 w0>(Input<t0>)|WindowRows<a1 o1 w1>(Bind<n2 a3>(Input<t1>))|"
		"t1 := t0;a1 := a0;o1 := o0;Context(n0) := w0;Subquery(a2,t2) := n0;"
		"n2 := n0;a3 := a2;n1 := Column(a2);w1 := Context(w0,n1)",
		"MaxOneRow(Input<t0>)|AssertMaxOneRow(Input<t1>)|TableEq(t1,t0)",
		"MaxOneRow(Input<t0>)|AssertMaxOneRow(Input<t1>)|t1 := t0",
		"RowNumber<a0 o0 r0>(Input<t0>)|RowNumber<a1 o1 r1>(Input<t1>)|"
		"TableEq(t1,t0);AttrsEq(a1,a0);OrderEq(o1,o0);RankEq(r1,r0);"
		"OrderEmpty(o0);RankAttrs(a2,r0);ErrorFree(r0);Deterministic(r1)",
		// Operators remain freely composable: bag set rewrites can construct an
		// occurrence-tagged semi join from two arbitrary inputs.
		"Intersect<a0 s0 a1 a2>(Input<t0>,Input<t1>)|Proj<a9 s1>(SemiJoin<p0 "
		"a3 a4>(RowNumber<a5 o0 r0>(Input<t2>),RowNumber<a6 o1 r1>(Input<t3>)))|"
		"AttrsSub(a1,t0);AttrsSub(a2,t1);TableEq(t2,t0);TableEq(t3,t1);"
		"AttrsEq(a5,a1);AttrsEq(a6,a2);OrderEmpty(o0);OrderEmpty(o1);"
		"RankAttrs(a7,r0);RankAttrs(a8,r1);AttrsUnion(a3,a5,a7);"
		"AttrsUnion(a4,a6,a8);PredicateNullSafeEq(p0,a3,a4);AttrsEq(a9,a5);"
		"SchemaEq(s1,s0);ErrorFree(r0);ErrorFree(r1)",
	};

	for (ULONG ul = 0; ul < GPOS_ARRAY_SIZE(rgsz); ul++)
	{
		if (!FRoundTrips(mp, rgsz[ul]))
		{
			return GPOS_FAILED;
		}
	}
	return GPOS_OK;
}

//---------------------------------------------------------------------------
// Symbol arity: wrong number of symbols inside <...> is rejected; correct
// number accepted.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_SymbolArity()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	// Filter needs 2 (<pred attrs>); one is an error.
	CDSLRule *bad = Parse(mp, "Filter<p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	// Agg accepts the corpus's 5-symbol form and current SQLSolver's 6-symbol
	// extension, but neither 4 nor 7 symbols.
	bad = Parse(mp, "Agg<a0 a1 f0 s0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	bad = Parse(
		mp,
		"Agg<a0 a1 a2 a3 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	CDSLRule *agg5 = Parse(
		mp, "Agg<a0 a1 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	CDSLRule *agg6 = Parse(
		mp,
		"Agg_max<a0 a1 a2 f0 s0 p0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr == agg5 || nullptr == agg6)
	{
		CRefCount::SafeRelease(agg5);
		CRefCount::SafeRelease(agg6);
		return GPOS_FAILED;
	}
	agg5->Release();
	agg6->Release();
	// Union keeps the legacy zero-symbol form and accepts exactly two output
	// symbols; a partial output declaration is ambiguous and rejected.
	bad = Parse(
		mp, "Union<a0>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	CDSLRule *union0 = Parse(
		mp, "Union(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *union2 = Parse(
		mp, "Union<a0 s0>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	if (nullptr == union0 || nullptr == union2)
	{
		CRefCount::SafeRelease(union0);
		CRefCount::SafeRelease(union2);
		return GPOS_FAILED;
	}
	union0->Release();
	union2->Release();
	// Join keeps the legacy two-key form and independently accepts a complete
	// predicate/dependency triple, output pair, and keyed residual triple.
	// A three-attrs declaration is not the predicate-only <p a a> form.
	bad = Parse(
		mp,
		"InnerJoin<a0 a1 a2>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	CDSLRule *join2 = Parse(
		mp,
		"InnerJoin<a0 a1>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *join3 = Parse(
		mp,
		"InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *join4 = Parse(
		mp,
		"InnerJoin<a0 a1 a2 s0>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *join5 = Parse(
		mp,
		"InnerJoin<a0 a1 p0 a2 a3>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *join7 = Parse(
		mp,
		"InnerJoin<a0 a1 a2 s0 p0 a3 a4>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	bad = Parse(
		mp,
		"InnerJoin<a0 a1 a2 s0 p0 a3>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	if (nullptr == join2 || nullptr == join3 || nullptr == join4 ||
		nullptr == join5 ||
		nullptr == join7 || nullptr != bad)
	{
		CRefCount::SafeRelease(join2);
		CRefCount::SafeRelease(join3);
		CRefCount::SafeRelease(join4);
		CRefCount::SafeRelease(join5);
		CRefCount::SafeRelease(join7);
		CRefCount::SafeRelease(bad);
		return GPOS_FAILED;
	}
	join2->Release();
	join3->Release();
	join4->Release();
	join5->Release();
	join7->Release();
	// SemiJoin always binds one complete predicate and its exact dependencies.
	bad = Parse(
		mp,
		"SemiJoin<a0 a1 a2>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *semiJoin = Parse(
		mp,
		"SemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	if (nullptr != bad || nullptr == semiJoin)
	{
		CRefCount::SafeRelease(bad);
		CRefCount::SafeRelease(semiJoin);
		return GPOS_FAILED;
	}
	semiJoin->Release();
	// InSub keeps its equality-only one-symbol corpus form and accepts the
	// complete key/predicate/dependency extension, but no partial declaration.
	bad = Parse(
		mp,
		"InSubFilter<a0 a1>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *insub1 = Parse(
		mp, "InSubFilter<a0>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	CDSLRule *insub5 = Parse(
		mp,
		"InSubFilter<a0 a1 p0 a2 a3>(Input<t0>,Input<t1>)|Input<t2>|"
		"TableEq(t2,t0)");
	if (nullptr != bad || nullptr == insub1 || nullptr == insub5)
	{
		CRefCount::SafeRelease(bad);
		CRefCount::SafeRelease(insub1);
		CRefCount::SafeRelease(insub5);
		return GPOS_FAILED;
	}
	insub1->Release();
	insub5->Release();
	// Correct arities parse.
	CDSLRule *ok =
		Parse(mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr == ok)
	{
		return GPOS_FAILED;
	}
	ok->Release();
	return GPOS_OK;
}

//---------------------------------------------------------------------------
// Aliases: ExistsFilter->Exists, SimpleFilter/PlainFilter->Filter; Proj*
// distinct; SortAsc/SortDesc direction; Union* distinct. Verified via the
// canonical round-trip: an aliased input prints as its canonical form.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_Aliases()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	struct
	{
		const CHAR *in;
		const CHAR *canonical;
	} rg[] = {
		{"ExistsFilter(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)",
		 "Exists(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)"},
		{"NotExistsFilter(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)",
		 "NotExists(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)"},
		{"LeftSemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Input<t2>|"
		 "TableEq(t2,t0)",
		 "SemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|Input<t2>|"
		 "TableEq(t2,t0)"},
		{"LeftSemiApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|Input<t2>|"
		 "TableEq(t2,t0)",
		 "SemiApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|Input<t2>|"
		 "TableEq(t2,t0)"},
		{"SimpleFilter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)",
		 "Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)"},
		{"PlainFilter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)",
		 "Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)"},
		{"SortDesc<a0>(Input<t0>)|SortDesc<a1>(Input<t1>)|TableEq(t1,t0);"
		 "AttrsEq(a1,a0)",
		 "SortDesc<a0>(Input<t0>)|SortDesc<a1>(Input<t1>)|TableEq(t1,t0);"
		 "AttrsEq(a1,a0)"},
	};

	for (ULONG ul = 0; ul < GPOS_ARRAY_SIZE(rg); ul++)
	{
		CDSLRule *rule = Parse(mp, rg[ul].in);
		if (nullptr == rule)
		{
			return GPOS_FAILED;
		}
		CWStringDynamic str(mp);
		COstreamString oss(&str);
		IOstream &os = oss;
		rule->OsPrint(os);
		rule->Release();
		CWStringConst expected(mp, rg[ul].canonical);
		if (!str.Equals(&expected))
		{
			return GPOS_FAILED;
		}
	}
	return GPOS_OK;
}

//---------------------------------------------------------------------------
// Source captures remain separate from their typed target references.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_SymbolNamespace()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	const std::string source = "Filter<Not(Not(p0)) a0>(Input<t0>)|";
	CDSLRule *compact = Parse(mp, (source + "Filter<p0 a0>(Input<t0>)|"
		"ErrorFree(p0, t0);Deterministic(t0,p0)").c_str());
	CDSLRule *expanded = Parse(mp, (source + "Filter<p3 a1>(Input<t1>)|"
		"ErrorFree(p0);ErrorFree(t0);Deterministic(t0);Deterministic(p0);"
		"t1 := t0;p3 := p0;a1 := a0").c_str());
	const BOOL same = compact && expanded &&
		std::string(compact->SzIdentity()) == expanded->SzIdentity();
	CRefCount::SafeRelease(compact);
	CRefCount::SafeRelease(expanded);
	if (!same)
		return GPOS_FAILED;
	const std::string filter = "Filter<p0 a0>(Input<t0>)|";
	const std::string pattern = "Not(p2) := p1;Not(p1) := p0";
	CAutoRef<CDSLRule> direct(Parse(mp, (filter + "Filter<p2 a0>(Input<t0>)|" + pattern).c_str()));
	CAutoRef<CDSLRule> alias(Parse(mp, (filter + "Filter<p3 a1>(Input<t1>)|" + pattern +
		";t1 := t0;p3 := p2;a1 := a0").c_str()));
	if (!direct.Value() || !alias.Value() ||
		std::string(direct->SzIdentity()) != alias->SzIdentity())
		return GPOS_FAILED;
	for (const char *bad : {"Not(p2) := p1", "Not(p2) := p0;p2 := Not(p0)",
							"Not(p2) := p1;Not(p1) := p2"})
	{
		CAutoRef<CDSLRule> invalid(Parse(mp, (filter + "Filter<p2 a0>(Input<t0>)|" + bad).c_str()));
		if (invalid.Value()) return GPOS_FAILED;
	}
	for (const char *op : {"Proj", "Proj*"})
	{
		const std::string start = std::string("Proj<a0 s0>(Input<t0>)|") + op;
		CAutoRef<CDSLRule> implicit(Parse(mp, (start + "<a1>(Input<t0>)|OutputAttrs(a1,t0);ErrorFree(t0)").c_str()));
		CAutoRef<CDSLRule> named(Parse(mp, (start + "<a1 s1>(Input<t0>)|OutputAttrs(a1,t0);"
			"SchemaFromAttrs(s1,a1);ErrorFree(t0)").c_str()));
		if (!implicit.Value() || !named.Value() ||
			std::string(implicit->SzIdentity()) != named->SzIdentity())
			return GPOS_FAILED;
	}
	for (const char *op : {"Union", "Union*", "Intersect", "Intersect*", "Except", "Except*"})
	{
		const std::string start = std::string("Union<a0 s0 a1 a2>(Input<t0>,Input<t1>)|") + op;
		const std::string end = ">(Input<t1>,Input<t0>)|a3 := a0;a4 := a2;a5 := a1";
		CAutoRef<CDSLRule> implicit(Parse(mp, (start + "<a3 a4 a5" + end).c_str()));
		CAutoRef<CDSLRule> named(Parse(mp, (start + "<a3 s1 a4 a5" + end +
			";SchemaFromAttrs(s1,a3)").c_str()));
		if (!implicit.Value() || !named.Value() ||
			std::string(implicit->SzIdentity()) != named->SzIdentity())
			return GPOS_FAILED;
	}
	const std::string joined = "Union<a0 s0 a1 a2>(InnerJoin<p0 a3 a4>(Input<t0>,Input<t1>),Input<t2>)|";
	const std::string arms = "(Input<t2>,InnerJoin<p0 a3 a4>(Input<t0>,Input<t1>))|a5 := a0;a6 := a2;a7 := a1;";
	CAutoRef<CDSLRule> swapped(Parse(mp, (joined + "Union<a5 a6 a7>" + arms +
		"AttrsSub(p0,t0,t1);ErrorFree(t0,t1)").c_str()));
	CAutoRef<CDSLRule> mapped(Parse(mp, (joined + "Union<a5 s1 a6 a7>" + arms +
		"AttrsSub(a3,t0);AttrsSub(a4,t1);ErrorFree(t0);ErrorFree(t1);SchemaFromAttrs(s1,a5)").c_str()));
	if (!swapped.Value() || !mapped.Value() ||
		std::string(swapped->SzIdentity()) != mapped->SzIdentity())
		return GPOS_FAILED;
	CAutoRef<CDSLRule> captured(Parse(mp, "Filter<p0 a0>(Input<t0>)|Proj<a0>(Input<t0>)|"));
	CAutoRef<CDSLRule> bound(Parse(mp, "Filter<p0 a0>(Input<t0>)|Proj<a1 s0>(Input<t1>)|"
		"SchemaFromAttrs(s0,a1);t1 := t0;a1 := a0"));
	if (!captured.Value() || !bound.Value() ||
		std::string(captured->SzIdentity()) != bound->SzIdentity())
		return GPOS_FAILED;
	const std::string merge = "Compute<e0 a0 s0>(ProjectSet<e1 a1 s1>(Input<t0>))|"
		"ProjectSet<ExprConcat(e0,e1) a2 s2>(Input<t0>)|AttrsUnion(a2,a0,a1);";
	for (const char *args : {"(s2,s0,s1)", "(s2,s1,a0)"})
	{
		CAutoRef<CDSLRule> compact(Parse(mp, (merge + "AttrsUnion" + args).c_str()));
		CAutoRef<CDSLRule> typed(Parse(mp, (merge + "SchemaUnion" + args).c_str()));
		if (!compact.Value() || !typed.Value() ||
			std::string(compact->SzIdentity()) != typed->SzIdentity())
			return GPOS_FAILED;
	}
	for (const char *invalid : {"AttrsUnion(s2,a0,s1)", "AttrsUnion(s2,s1,e1)",
								"AttrsUnion(s2,s2,s1)", "AttrsUnion(s2,s1,s0);AttrsUnion(a3,s1,s0)"})
	{
		CAutoRef<CDSLRule> bad(Parse(mp, (merge + invalid).c_str()));
		if (bad.Value()) return GPOS_FAILED;
	}
	const std::string group = "Agg<a0 a1 a2 f0 s0 p0>(Input<t0>)|"
		"Agg<a3 a4 a5 f1 s1 p1>(Input<t1>)|t1 := t0;a3 := a0;a5 := a2;s1 := s0;p1 := p0;";
	CAutoRef<CDSLRule> deps(Parse(mp, (group + "a4 := ScalarDeps(f1);f1 := f0").c_str()));
	CAutoRef<CDSLRule> functions(Parse(mp, (group + "f1 := f0;FuncAttrs(a4,f1)").c_str()));
	if (!deps.Value() || !functions.Value() ||
		std::string(deps->SzIdentity()) != functions->SzIdentity())
		return GPOS_FAILED;
	for (const char *invalid : {"a1 := ScalarDeps(f1);a4 := a1", "ScalarDeps(f0) := a1;a4 := a1",
								"a4 := ScalarDeps(f1);a4 := a1", "a4 := ScalarDeps(f1);FuncAttrs(a4,f1)",
								"a4 := ScalarDeps(f1);a4 := ScalarDeps(f0)", "a4 := ScalarDeps(s0)"})
	{
		CAutoRef<CDSLRule> bad(Parse(mp, (group + "f1 := f0;" + invalid).c_str()));
		if (bad.Value()) return GPOS_FAILED;
	}
	// The two domains follow the named predicate, even with keys or an Apply correlation.
	for (const char *tree : {"InnerJoin<a2 a3 p0 a0 a1>(Input<t0>,Input<t1>)",
							 "SemiApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)",
							 "AntiJoinNotIn<p1 a2 a3 p0 a0 a1>(Input<t0>,Input<t1>)",
							 "SemiApply<p1 a2 a3 a1>(Input<t1>,Filter<p0 a0 a1>(Input<t0>))"})
	{
		const std::string pair = std::string(tree) + "|Input<t2>|t2 := t0;";
		CAutoRef<CDSLRule> scoped(Parse(mp, (pair + "AttrsSub(p0,t0,t1)").c_str()));
		CAutoRef<CDSLRule> explicit_reads(Parse(mp, (pair + "AttrsSub(a0,t0);AttrsSub(a1,t1)").c_str()));
		if (!scoped.Value() || !explicit_reads.Value() ||
			std::string(scoped->SzIdentity()) != explicit_reads->SzIdentity())
			return GPOS_FAILED;
	}
	CDSLRule *bad = CDSLRuleParser::PdslruleParse(
		mp, "Input<t0>|Input<t0>|", nullptr, nullptr, EDslSyntax::V1);
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	for (auto text : {"Input<t0>|Input<t0>|t0 := t0",
					  "Proj<a0>(Input<t0>)|Input<t0>|",
					  "Union<a0 a1 a2>(Input<t0>,Input<t1>)|Input<t0>|",
					  "Input<t0>|Union<a0 s0 a1>(Input<t0>,Input<t0>)|OutputAttrs(a0,t0);a1 := a0",
					  "Input<t0>|Proj<t0>(Input<t0>)|",
					  "Input<t0>|Proj<a0>(Input<t0>)|",
					  "Filter<p0 a0>(Input<t0>)|Input<t0>|AttrsSub(p0,t0,t0)",
					  "Filter<p0 a0 a1>(Input<t0>)|Input<t0>|AttrsSub(p0,t0,p0)",
					  "Filter<p0 a0 a1>(Input<t0>)|Input<t0>|AttrsSub(a0,t0,t0)",
					  "Filter<p0 a0 a1>(Filter<p0 a2 a3>(Input<t0>))|Input<t0>|AttrsSub(p0,t0,t0)",
					  "Input<t0>|Filter<p0 a0 a1>(Input<t0>)|AttrsSub(p0,t0,t0)",
					  "Input<t0>|Input<t1>|t1 := t0;ErrorFree(t0,t9)",
					  "Input<t0>|Input<t1>|t1 := t0;Deterministic(t0,)",
					  "Proj<a0 s0>(Input<t0>)|Proj<a1 a0>(Input<t1>)|t1 := t0;a1 := a0"})
	{
		bad = Parse(mp, text);
		if (bad)
		{
			bad->Release();
			return GPOS_FAILED;
		}
	}
	// disjoint names + cross-side constraint -> OK.
	CDSLRule *ok = Parse(mp, "Input<t0>|Input<t1>|TableEq(t1,t0)");
	if (nullptr == ok)
	{
		return GPOS_FAILED;
	}
	ok->Release();
	// A same-side identifier is one capture, not two captures tied together
	// by a redundant Eq premise. Repeated operator occurrences reuse it.
	CDSLRule *same_side = Parse(
		mp, "InnerJoin<a0 a0>(Input<t0>,Input<t0>)|Input<t1>|t1 := t0");
	if (nullptr == same_side)
	{
		return GPOS_FAILED;
	}
	same_side->Release();
	CDSLRule *nested_same_side = Parse(
		mp,
		"InSubFilter<a1>(InSubFilter<a0>(Input<t0>,Input<t1>),Input<t1>)|"
		"InSubFilter<a2>(Input<t3>,Input<t4>)|AttrsEq(a0,a1);"
		"AttrsSub(a0,t0);AttrsSub(a1,t0);t3 := t0;t4 := t1;a2 := a0");
	if (nullptr == nested_same_side)
	{
		return GPOS_FAILED;
	}
	nested_same_side->Release();
	return GPOS_OK;
}

//---------------------------------------------------------------------------
// Constraints: arity enforced (Reference=4, Unique=2); unknown constraint
// rejected; constraint referencing an undeclared symbol rejected.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_Constraints()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	// Reference with 2 args (needs 4) -> error.
	for (const CHAR *invalid : {
		"Input<t0>|Input<t1>|SliceCompose(t0,t0,t0,t0,t1,t1)",
		"Limit<n0 n1>(Input<t0>)|Input<t1>|SliceCompose(n0,n1,n0,n1,n0)",
		// Constructive metadata cannot override a binding or consume itself.
		"Limit<n0 n1>(Input<t0>)|Limit<n2 n3>(Input<t1>)|"
		"t1 := t0;n2 := n0;SliceCompose(n0,n1,n0,n1,n2,n3)",
		"Limit<n0 n1>(Input<t0>)|Limit<n2 n3>(Input<t1>)|"
		"t1 := t0;SliceCompose(n2,n1,n0,n1,n2,n3)"})
	{
		CDSLRule *rule = Parse(mp, invalid);
		if (nullptr != rule)
		{
			rule->Release();
			return GPOS_FAILED;
		}
	}
	CDSLRule *bad = Parse(mp, "Input<t0>|Input<t1>|Reference(t1,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	// unknown constraint name -> error.
	bad = Parse(mp, "Input<t0>|Input<t1>|Frobnicate(t1,t0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	for (const CHAR *retired : {"ExprEq", "ExprListScalarSubquery", "ExprListExists",
		"ExprListNotExists", "ExprListAny", "ExprListAll", "PredicateAny", "PredicateAll"})
	{
		GPOS_UNITTEST_ASSERT(EdslconSentinel == CDSLConstraintKindTable::Parse(retired));
		for (const CHAR *syntax : {"(t0,t1)", "(t1) := t0"})
		{
			std::string text = std::string("Input<t0>|Input<t1>|") + retired + syntax;
			CDSLRule *rule = Parse(mp, text.c_str());
			const BOOL rejected = nullptr == rule;
			CRefCount::SafeRelease(rule);
			GPOS_UNITTEST_ASSERT(rejected);
		}
	}
	// constraint referencing undeclared symbol -> error.
	bad = Parse(mp, "Input<t0>|Input<t1>|TableEq(t1,t9)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	// A constructive output may introduce a target-local value, and subsequent
	// constraints may consume it in declaration order.
	const CHAR *szLocal =
		"Input<t0>|Proj*<a0 s0>(Input<t1>)|TableEq(t1,t0);"
		"OutputAttrs(a9,t0);Unique(t0,a9);AttrsUnion(a0,a9,a9);SchemaFromAttrs(s0,a0)";
	CDSLRule *local = Parse(mp, szLocal);
	if (nullptr == local || !FRoundTrips(mp, szLocal))
	{
		CRefCount::SafeRelease(local);
		return GPOS_FAILED;
	}
	local->Release();

	// An undeclared input is never inferred merely because the same constraint
	// has a constructive output.
	bad = Parse(mp, "Input<t0>|Input<t1>|AttrsUnion(a9,a8,a7)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}

	// Constructive predicate constraints compile into one typed, transitive
	// expression-definition graph. Duplicate definitions are rejected.
	CDSLRule *definitions = Parse(
		mp,
		"InnerApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"
		"InnerJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1);PredicateAnd(p3,p0,p1);"
		"PredicateAnd(p2,p3,p1);AttrsUnion(a5,a0,a4);"
		"AttrsUnion(a6,a1,a3)");
	if (nullptr == definitions)
	{
		return GPOS_FAILED;
	}
	const CDSLSymbol *psymP0 =
		(*definitions->PfragSrc()->PopRoot()->Pdrgpsym())[0];
	const CDSLSymbol *psymP1 =
		(*(*definitions->PfragSrc()->PopRoot())[1]->Pdrgpsym())[0];
	const CDSLSymbol *psymP2 =
		(*definitions->PfragTgt()->PopRoot()->Pdrgpsym())[0];
	const auto *outer = definitions->Pexprdefs()->Pdef(psymP2);
	const auto *inner = nullptr != outer && 2 == outer->Arity()
		? definitions->Pexprdefs()->Pdef(outer->PsymOperand(0)) : nullptr;
	const BOOL fDefinitionGraph = nullptr != inner && 2 == inner->Arity() &&
		EdslexprAnd == outer->Edslexpr() && EdslexprAnd == inner->Edslexpr() &&
		psymP2 == outer->PsymOutput() && psymP1 == outer->PsymOperand(1) &&
		psymP0 == inner->PsymOperand(0) && psymP1 == inner->PsymOperand(1) &&
		definitions->Pexprdefs()->FUses(psymP2, psymP0);
	definitions->Release();
	if (!fDefinitionGraph)
	{
		return GPOS_FAILED;
	}
	bad = Parse(
		mp,
		"InnerApply<p0 a0 a1 a2>(Input<t0>,Filter<p1 a3 a4>(Input<t1>))|"
		"InnerJoin<p2 a5 a6>(Input<t2>,Input<t3>)|"
		"PredicateAnd(p2,p0,p1);PredicateAnd(p2,p1,p0)");
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}

	// well-formed Reference(4) + Unique(2) -> OK.
	CDSLRule *ok = Parse(
		mp,
		"LeftJoin<a0 a1>(Input<t0>,Input<t1>)|InnerJoin<a2 a3>(Input<t2>,"
		"Input<t3>)|Reference(t0,a0,t1,a1);Unique(t0,a0);TableEq(t2,t0);"
		"TableEq(t3,t1);AttrsEq(a2,a0);AttrsEq(a3,a1)");
	if (nullptr == ok)
	{
		return GPOS_FAILED;
	}
	ok->Release();
	return GPOS_OK;
}

//---------------------------------------------------------------------------
// Whitespace robustness: spaces around '|' ';' ',' are tolerated (WS skipped),
// while spaces INSIDE <...> remain the real symbol separator.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_Whitespace()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	// spaces around bars and commas
	CDSLRule *ok = Parse(
		mp, "Filter<p0 a0>(Input<t0>) | Input<t1> | TableEq(t1, t0)");
	if (nullptr == ok)
	{
		return GPOS_FAILED;
	}
	ok->Release();
	return GPOS_OK;
}

//---------------------------------------------------------------------------
// Loader: EQ-only admission. A conditional kernel certificate is not an EQ
// verdict until the source adapter has discharged its application obligations.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_Loader()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	const CHAR *sz_buf =
		"# a comment\n"
		"\n"
		"Input<t0>|Input<t1>|TableEq(t1,t0)\tEQ\n"
		"Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|TableEq(t1,t0);"
		"AttrsEq(a1,a0);SchemaEq(s1,s0)\tNEQ\n"
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
		"t1 := t0;e1 := e0;a1 := a0;s1 := s0\tCONDITIONAL\n";

	CDSLRuleLoader::SLoadStats stats;
	CWStringDynamic strErrs(mp);
	CDSLRuleArray *pdrg = CDSLRuleLoader::PdrgpdslruleLoadBuffer(
		mp, sz_buf, true /*fEqOnly*/, &stats, &strErrs);

	BOOL ok = (nullptr != pdrg) && (1 == pdrg->Size()) &&
			  (3 == (*pdrg)[0]->UlSourceLine()) &&
			  (1 == stats.ul_admitted) && (2 == stats.ul_skipped) &&
			  (0 == stats.ul_failed);
	if (nullptr != pdrg)
	{
		pdrg->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

//---------------------------------------------------------------------------
// Errors: a syntactically broken rule returns NULL and a non-empty message,
// and does not crash.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLParserTest::EresUnittest_Errors()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();

	CWStringDynamic strErr(mp);
	// missing target segment
	CDSLRule *bad =
		CDSLRuleParser::PdslruleParse(mp, "Filter<p0 a0>(Input<t0>)", nullptr,
									  &strErr);
	if (nullptr != bad)
	{
		bad->Release();
		return GPOS_FAILED;
	}
	if (0 == strErr.Length())
	{
		return GPOS_FAILED;
	}
	CWStringDynamic strTypeErr(mp);
	bad = CDSLRuleParser::PdslruleParse(
		mp,
		"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
		"TableEq(t1,t0);DepsDisjoint(e0,t0)",
		nullptr, &strTypeErr);
	if (nullptr != bad || 0 == strTypeErr.Length())
	{
		CRefCount::SafeRelease(bad);
		return GPOS_FAILED;
	}
	CWStringDynamic strAssertErr(mp);
	bad = CDSLRuleParser::PdslruleParse(
		mp,
		"Assert<p0 a0>(Input<t0>)|Assert<p1 a1>(Input<t1>)|"
		"TableEq(t1,t0);PredicateEq(p1,p0);AttrsEq(a1,a0)",
		nullptr, &strAssertErr);
	if (nullptr != bad || 0 == strAssertErr.Length())
	{
		CRefCount::SafeRelease(bad);
		return GPOS_FAILED;
	}
	return GPOS_OK;
}
