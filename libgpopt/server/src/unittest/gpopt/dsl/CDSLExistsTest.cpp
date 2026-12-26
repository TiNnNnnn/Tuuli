//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLExistsTest.cpp
//
//	@doc:
//		Three-stage test using an unmodified real rule from
//		MONSOON/dataset/rules/rules.els.reduced.txt (line 486).
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLExistsTest.h"
#include "naucrates/base/IDatumInt4.h"
#include "naucrates/md/IMDTypeInt4.h"

#include "gpos/common/CAutoRef.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/COrderSpec.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLPlanTemplate.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/dsl/CDSLRulePrefixIndex.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/dsl/CDSLRewriteDecision.h"
#include "gpopt/engine/CEngine.h"
#include "gpopt/metadata/CName.h"
#include "gpopt/operators/CLogicalBitmapTableGet.h"
#include "gpopt/operators/CLogicalGet.h"
#include "gpopt/search/CMemo.h"
#include "gpopt/search/CGroupExpression.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApply.h"
#include "gpopt/operators/CLogicalLeftSemiApply.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubqueryNotExists.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarNullTest.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/operators/CScalarSubqueryAll.h"
#include "gpopt/xforms/CXformContext.h"
#include "gpopt/xforms/CXformResult.h"
#include "gpopt/xforms/CXformSimplifyProjectWithSubquery.h"
#include "gpopt/xforms/CXformSimplifySelectWithSubquery.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

#define GPOPT_DSL_CORPUS_EXISTS_AGG_PROJ_RULE                              \
	"Exists(Agg<a0 a1 f0 s0 p0>(Input<t0>),Proj<a2 s1>(Input<t1>))|"     \
	"Exists(Agg<a3 a4 f1 s2 p1>(Input<t2>),Proj<a5 s3>(Input<t3>))|"     \
	"AttrsSub(a0,t0);AttrsSub(a1,t0);AttrsSub(a2,t1);"                    \
	"TableEq(t2,t0);TableEq(t3,t1);AttrsEq(a3,a0);AttrsEq(a4,a1);"       \
	"AttrsEq(a5,a2);PredicateEq(p1,p0);SchemaEq(s2,s0);"                 \
	"SchemaEq(s3,s1);FuncEq(f1,f0)"

#define GPOPT_DSL_NOT_EXISTS_DISTINCT_DROP_RULE                            \
	"NotExists(Input<t0>,Proj*<a0 s0>(Input<t1>))|"                      \
	"NotExists(Input<t2>,Proj<a1 s1>(Input<t3>))|"                       \
	"AttrsSub(a0,t1);t2 := t0;t3 := t1;a1 := a0;s1 := s0"

#define GPOPT_DSL_PREDICATE_EXISTS_IDENTITY_RULE                         \
	"Exists<p0 a0 a1>(Input<t0>,Input<t1>)|"                            \
	"Exists<p1 a2 a3>(Input<t2>,Input<t3>)|"                            \
	"AttrsSub(a0,t0);AttrsSub(a1,t1);TableEq(t2,t0);TableEq(t3,t1);"   \
	"PredicateEq(p1,p0);AttrsEq(a2,a0);AttrsEq(a3,a1)"

#define GPOPT_DSL_EXPRESSION_DEFINED_EXISTS_RULE                       \
	"Filter<Exists(t3) a0>(Input<t0>)|SemiApply(Input<t1>,Input<t2>)|" \
	"t1 := t0;t2 := t3"

#define GPOPT_DSL_EXPRESSION_DEFINED_NOT_EXISTS_RULE                        \
	"Filter<Not(Exists(t3)) a0>(Input<t0>)|AntiApply(Input<t1>,Input<t2>)|" \
	"t1 := t0;t2 := t3"

static GPOS_RESULT
EresSafeFilterMerge()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (ULONG kind = 0; kind < 6; kind++)
	for (BOOL stale : {false, true})
	{
		const BOOL correlated = 1 == kind;
		const std::string text = std::string(
			"Filter<p0 a0 a1>(Filter<p1 a2 a3>(Input<t0>))|Filter<p2 a4 a5>(Input<t1>)|"
			"t1 := t0;p2 := And(p0,p1);") +
			(stale ? "a4 := a0;" : "AttrsUnion(a4,a0,a2);") + "AttrsUnion(a5,a1,a3);" +
			"AttrsSub(a0,t0);AttrsSub(a2,t0);Deterministic(p0);Deterministic(p1);ErrorFree(p0);ErrorFree(p1)";
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *cols = nullptr, *outerCols = nullptr;
		CExpression *input = fix.PexprLogicalGet("merge_input", 2, &cols);
		CExpression *outer = fix.PexprLogicalGet("merge_outer", 1, &outerCols);
		CExpression *first = fix.PexprEqPred((*cols)[0], (*cols)[0]);
		CExpression *second = fix.PexprEqPred((*cols)[1], correlated ? (*outerCols)[0] : (*cols)[1]);
		if (2 <= kind)
		{
			second->Release();
			CExpression *on = fix.PexprEqPred((*outerCols)[0], (*cols)[1]);
			CExpression *query = fix.PexprLogicalSelect(outer, on);
			on->Release();
			if (5 == kind)
			{
				// Keep an unbounded correlated scalar input without requiring
				// catalog-backed constraint metadata for this synthetic Get.
				query->Release(); outer->AddRef();
				query = CUtils::PexprAddProjection(mp, outer,
					CUtils::PexprScalarIdent(mp, (*cols)[1]));
			}
			if (4 == kind)
				query = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CLogicalLimit(mp, GPOS_NEW(mp) COrderSpec(mp), true, true, false),
					query, CUtils::PexprScalarConstInt8(mp, 0), CUtils::PexprScalarConstInt8(mp, 1));
			COperator *op = 5 == kind ? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubquery(mp, (*outerCols)[0], false, false))
				: 3 == kind ? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
				: GPOS_NEW(mp) CScalarSubqueryExists(mp);
			second = GPOS_NEW(mp) CExpression(mp, op, query);
			if (5 == kind)
				second = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarNullTest(mp), second);
		}
		CExpression *inner = fix.PexprLogicalSelect(input, second);
		CExpression *source = fix.PexprLogicalSelect(inner, first);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL captured = CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model);
		const BOOL matched = captured && CDSLConstraintChecker(mp).FCheck(rule, model);
		CDSLInstantiator inst(mp);
		CExpression *target = matched ? inst.PexprInstantiate(rule, model) : nullptr;
		if (!captured || matched != (kind < 5) || ((stale || 5 <= kind) != (nullptr == target)))
			GPOS_TRACE_FORMAT("Filter merge correlated=%d stale=%d matched=%d built=%d", correlated, stale, matched, nullptr != target);
		// Capturing a query is not evidence that reordering it is safe.
		ok &= captured && matched == (kind < 5) && ((stale || 5 <= kind) == (nullptr == target));
		if (2 <= kind && kind < 5 && !stale)
		{
			// The typed rule must retain the legacy rule's safe subquery domain.
			CDSLRule *legacy = CDSLRuleParser::PdslruleParse(mp,
				"Filter<p0 a0 a1>(Filter<p1 a2 a3>(Input<t0>))|Filter<p2 a4 a5>(Input<t1>)|"
				"TableEq(t1,t0);PredicateAnd(p2,p0,p1);AttrsUnion(a4,a0,a2);AttrsUnion(a5,a1,a3);"
				"AttrsSub(a0,t0);AttrsSub(a2,t0);Deterministic(p0);Deterministic(p1);Deterministic(p2);"
				"ErrorFree(p0);ErrorFree(p1);ErrorFree(p2)", "EQ", &error);
			GPOS_UNITTEST_ASSERT(nullptr != legacy);
			CDSLModel *legacyModel = GPOS_NEW(mp) CDSLModel(mp);
			CDSLInstantiator legacyInst(mp);
			const BOOL legacyMatched = CDSLMatcher(mp, legacy).FMatch(legacy->PfragSrc()->PopRoot(), source, legacyModel) &&
				CDSLConstraintChecker(mp).FCheck(legacy, legacyModel);
			CExpression *legacyTarget = legacyMatched ? legacyInst.PexprInstantiate(legacy, legacyModel) : nullptr;
			ok &= nullptr != legacyTarget && nullptr != target && target->Matches(legacyTarget);
			CRefCount::SafeRelease(legacyTarget);
			legacyModel->Release(); legacy->Release();
		}
		if (nullptr != target)
		{
			CExpression *predicate = (*target)[1];
			ok &= COperator::EopLogicalSelect == target->Pop()->Eopid() && (*target)[0] == input &&
				CPredicateUtils::FAnd(predicate) && 2 == predicate->Arity() &&
				(*predicate)[0]->Matches(first) && (*predicate)[1]->Matches(second) &&
				target->DeriveOuterReferences()->Equals(source->DeriveOuterReferences());
		}
		CRefCount::SafeRelease(target);
		model->Release(); source->Release(); inner->Release(); first->Release(); second->Release();
		input->Release(); outer->Release(); rule->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresNestedFilterSplit()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	const CHAR *patterns[] = {"And(p0,And(p1,p2))", "And(And(p0,p1),p2)",
		"And(And(p0,p1),And(p2,p3))", "And(p0,And(p1,p2))"};
	for (ULONG shape = 0; shape < GPOS_ARRAY_SIZE(patterns); shape++)
	{
		const ULONG count = 2 == shape ? 4 : 3;
		std::string targetText = "Input<t1>", bindings = "t1 := t0";
		for (ULONG i = count; i-- > 0;)
		{
			const std::string p = "p" + std::to_string(i), n = "n" + std::to_string(i);
			const std::string output = "p" + std::to_string(i + 4), attrs = "a" + std::to_string(i + 1);
			targetText = "Filter<" + output + " " + attrs + ">(" + targetText + ")";
			bindings += ";" + output + " := " + p + ";" + n + " := BoolValue(" + p + ");" +
				attrs + " := ScalarDeps(" + n + ");ErrorFree(" + p + ");Deterministic(" + p + ")";
		}
		const std::string text = std::string("Filter<") + patterns[shape] +
			" a0>(Input<t0>)|" + targetText + "|" + bindings;
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *cols = nullptr;
		CExpression *input = fix.PexprLogicalGet("nested_filter", count, &cols);
		CExpressionArray *atoms = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG i = 0; i < count; i++) atoms->Append(fix.PexprEqPred((*cols)[i], (*cols)[i]));
		auto conjunction = [&](CExpression *left, CExpression *right) {
			left->AddRef(); right->AddRef();
			return GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd), left, right);
		};
		CExpression *predicate = nullptr;
		if (3 == shape)
		{
			// No implicit associativity bridge: a flat native AND is a different
			// source tree, even when its leaves happen to satisfy safety premises.
			atoms->AddRef();
			predicate = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd), atoms);
		}
		else
		{
			CExpression *pair = conjunction((*atoms)[0 == shape ? 1 : 0], (*atoms)[0 == shape ? 2 : 1]);
			CExpression *tail = 2 == shape ? conjunction((*atoms)[2], (*atoms)[3]) : nullptr;
			predicate = 0 == shape ? conjunction((*atoms)[0], pair) :
				conjunction(pair, nullptr == tail ? (*atoms)[2] : tail);
			pair->Release(); CRefCount::SafeRelease(tail);
		}
		CExpression *source = fix.PexprLogicalSelect(input, predicate);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		ok &= matched == (3 != shape);
		if (matched)
		{
			ok &= CDSLConstraintChecker(mp).FCheck(rule, model);
			CDSLInstantiator inst(mp);
			CExpression *target = inst.PexprInstantiate(rule, model), *current = target;
			for (ULONG i = 0; i < count && nullptr != current; i++)
			{
				if (COperator::EopLogicalSelect != current->Pop()->Eopid()) { ok = false; break; }
				ok &= (*current)[1]->Matches((*atoms)[i]);
				current = (*current)[0];
			}
			ok &= current == input;
			CRefCount::SafeRelease(target);
		}
		model->Release(); source->Release(); predicate->Release(); atoms->Release(); input->Release(); rule->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresIndependentFilterDependencies()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (ULONG kind = 0; kind < 3; kind++)
	for (ULONG deps = 0; deps < (2 == kind ? 3 : 4); deps++)
	{
		// Correct independent dependencies, then stale combined and swapped
		// dependencies, plus an invalid Column(two-column vector) constructor.
		// None may bypass exact target validation or fall back to inferred cols.
		const std::string text = std::string(
			"Filter<And(p0,p1) a0>(Input<t0>)|Filter<p2 a1>(Filter<p3 a2>(Input<t1>))|") +
			(0 == kind ? "" : "Exists(t2) := p1;") +
			"t1 := t0;p2 := p0;p3 := p1;n1 := BoolValue(p1);" +
			(3 == deps ? "n0 := Column(a0);" : "n0 := BoolValue(p0);") +
			(0 == deps || 3 == deps ? "a1 := ScalarDeps(n0);a2 := ScalarDeps(n1);" :
			 1 == deps ? "a1 := a0;a2 := a0;" : "a1 := ScalarDeps(n1);a2 := ScalarDeps(n0);") +
			"ErrorFree(p0);ErrorFree(p1);Deterministic(p0);Deterministic(p1)";
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("deps_left", 2, &lc);
		CExpression *right = fix.PexprLogicalGet("deps_right", 1, &rc);
		CExpression *first = fix.PexprEqPred((*lc)[0], (*lc)[0]);
		CExpression *second = nullptr;
		if (0 == kind)
			second = fix.PexprEqPred((*lc)[1], (*lc)[1]);
		else
		{
			CExpression *on = fix.PexprEqPred((*rc)[0], 1 == kind ? (*lc)[1] : (*rc)[0]);
			CExpression *input = fix.PexprLogicalSelect(right, on);
			on->Release();
			second = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), input);
		}
		first->AddRef(); second->AddRef();
		CExpression *both = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd), first, second);
		CExpression *source = fix.PexprLogicalSelect(left, both);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model) &&
			CDSLConstraintChecker(mp).FCheck(rule, model);
		CDSLInstantiator inst(mp);
		CExpression *target = matched ? inst.PexprInstantiate(rule, model) : nullptr;
		ok &= matched && ((0 == deps) == (nullptr != target));
		if (nullptr != target)
			ok &= COperator::EopLogicalSelect == target->Pop()->Eopid() &&
				COperator::EopLogicalSelect == (*target)[0]->Pop()->Eopid() &&
				(*(*target)[0])[0] == left && (*target)[1]->Matches(first) &&
				(*(*target)[0])[1]->Matches(second);
		CRefCount::SafeRelease(target);
		model->Release(); source->Release(); both->Release(); first->Release(); second->Release();
		left->Release(); right->Release(); rule->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresMemoSubqueryMarkerIdentity()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	const auto input = [&]() {
		CColRefArray *columns = GPOS_NEW(mp) CColRefArray(mp);
		columns->Append(fix.PcrCreateInt4("marker_input"));
		return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(
			mp, columns, GPOS_NEW(mp) IDatum2dArray(mp)));
	};
	for (BOOL eager : {false, true})
	for (ULONG kind = 0; kind < 4; ++kind)
	{
		const BOOL existential = kind < 2;
		const CHAR *names[] = {"Exists", "NotExists", "Any", "All"};
		const std::string capture = kind == 0 ? "Exists(t2) := p2;" : kind == 1
			? "Not(p3) := p2;Exists(t2) := p3;"
			: std::string(names[kind]) + "(c0,v0,a2,t2) := p2;";
		const std::string text =
			"Filter<p0 a0 a4>(Input<t0>)|Filter<p1 a1>(Bind<n2 a3>(Input<t1>))|"
			"t1 := t0;Context(n0) := p0;BoolValue(p2) := n0;" + capture +
			"n2 := n0;n1 := Column(a3);p1 := Context(p0,n1);a1 := ScalarDeps(p1)";
		CWStringDynamic error(mp);
		CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error));
		GPOS_UNITTEST_ASSERT(nullptr != rule.Value());
		CAutoRef<CDSLRule> other(CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error));
		GPOS_UNITTEST_ASSERT(nullptr != other.Value());
		CMemo memo(mp);
		const auto insert = [&](const auto &self, CExpression *expr) -> CGroupExpression * {
			CGroupArray *children = GPOS_NEW(mp) CGroupArray(mp);
			for (ULONG i = 0; i < expr->Arity(); ++i)
				children->Append(self(self, (*expr)[i])->Pgroup());
			expr->Pop()->AddRef();
			CGroupExpression *entry = GPOS_NEW(mp) CGroupExpression(mp,
				expr->Pop(), children, CXform::ExfInvalid, nullptr, false);
			CGroupExpression *canonical = nullptr;
			memo.PgroupInsert(nullptr, expr, entry, &canonical);
			if (entry != canonical) entry->Release();
			return canonical;
		};
		CAutoRef<CExpression> base(input());
		CAutoRef<CExpression> correlation(fix.PexprEqPred(
			base->DeriveOutputColumns()->PcrFirst(), fix.PcrCreateInt4("marker_parameter")));
		if (eager) base->AddRef();
		CAutoRef<CExpression> inner(eager ? base.Value() :
			fix.PexprLogicalSelect(base.Value(), correlation.Value()));
		inner->AddRef();
		CExpression *scalar = nullptr;
		if (existential)
			scalar = GPOS_NEW(mp) CExpression(mp, kind == 1
				? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
				: GPOS_NEW(mp) CScalarSubqueryExists(mp), inner.Value());
		else
		{
			CColRef *column = inner->DeriveOutputColumns()->PcrFirst();
			CAutoRef<CExpression> eq(fix.PexprEqPred(column, column));
			CScalarCmp *cmp = CScalarCmp::PopConvert(eq->Pop());
			cmp->MdIdOp()->AddRef();
			auto *name = GPOS_NEW(mp) CWStringConst(mp, cmp->Pstr()->GetBuffer());
			COperator *op = kind == 2
				? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryAny(mp, cmp->MdIdOp(), name, column))
				: GPOS_NEW(mp) CScalarSubqueryAll(mp, cmp->MdIdOp(), name, column);
			scalar = GPOS_NEW(mp) CExpression(mp, op, inner.Value(), CUtils::PexprScalarConstInt4(mp, 1));
		}
		CAutoRef<CExpression> predicate(scalar);
		CDSLRulePrefixIndex index(mp);
		index.Insert(rule.Value(), 0, COperator::EopLogicalSelect);
		CColRef *previous = nullptr;
		for (ULONG scope = 0; scope < 2; ++scope)
		{
			CAutoRef<CExpression> outer(input());
			CAutoRef<CExpression> source(fix.PexprLogicalSelect(outer.Value(), predicate.Value()));
			CGroupExpression *entry = insert(insert, source.Value());
			CAutoRef<CExpressionArray> bindings(index.PdrgpexprBindings(mp, entry));
			GPOS_UNITTEST_ASSERT(0 < bindings->Size());
			CExpression *bound = (*bindings)[0];
			auto *engine = CDSLRuleEngine::Instance();
			CDSLRewriteDecision *first = engine->PdecisionEvaluate(mp, rule.Value(), bound);
			CAutoRef<CExpressionArray> extracted(index.PdrgpexprBindings(mp, entry));
			GPOS_UNITTEST_ASSERT(0 < extracted->Size() && (*extracted)[0] != bound);
			CDSLRewriteDecision *again = engine->PdecisionEvaluate(mp, rule.Value(), (*extracted)[0]);
			if (EdsldecisionReady != first->Status() || EdsldecisionReady != again->Status())
				GPOS_TRACE_FORMAT("Bind Memo identity eager=%d kind=%d first=%d again=%d", eager, kind,
					first->Status(), again->Status());
			GPOS_UNITTEST_ASSERT(EdsldecisionReady == first->Status() &&
				EdsldecisionReady == again->Status());
			const auto markerOf = [](const CDSLRewriteDecision *decision) {
				return (*CLogicalApply::PopConvert((*decision->PexprTarget())[0]->Pop())->PdrgPcrInner())[0];
			};
			GPOS_UNITTEST_ASSERT((*first->PexprTarget())[0]->Pop()->Eopid() ==
				(eager && existential ? COperator::EopLogicalLeftOuterApply :
				 COperator::EopLogicalLeftOuterCorrelatedApply));
			CColRef *marker = markerOf(first);
			// Re-evaluating the same Memo occurrence must preserve its public
			// result identity, but another source scope stays fresh.
			GPOS_UNITTEST_ASSERT(nullptr != marker && marker != previous);
			GPOS_UNITTEST_ASSERT(marker == markerOf(again));
			CExpression *replay = again->PexprTarget();
			if (eager && existential)
			{
				// Only the private COUNT result is freshly allocated; public Bind
				// outputs retain their identity across Memo alternatives.
				CExpression *count = (*(*(*first->PexprTarget())[0])[1])[0];
				CExpression *replayedCount = (*(*(*replay)[0])[1])[0];
				GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == count->Pop()->Eopid() &&
					COperator::EopLogicalGbAgg == replayedCount->Pop()->Eopid());
				CColRef *column = count->DeriveOutputColumns()->PcrFirst();
				CColRef *replayedColumn = replayedCount->DeriveOutputColumns()->PcrFirst();
				GPOS_UNITTEST_ASSERT(column != marker && replayedColumn != marker);
				auto *mapping = GPOS_NEW(mp) UlongToColRefMap(mp);
				mapping->Insert(GPOS_NEW(mp) ULONG(replayedColumn->Id()), column);
				replay = replay->PexprCopyWithRemappedColumns(mp, mapping, false);
				mapping->Release();
			}
			else replay->AddRef();
			GPOS_UNITTEST_ASSERT(first->PexprTarget()->Matches(replay));
			replay->Release();
			// Select(outer, subquery) and Select(Select(outer, TRUE), subquery)
			// are different bindings in one logical scope, not new SQL occurrences.
			CAutoRef<CExpression> truth(CUtils::PexprScalarConstBool(mp, true));
			CAutoRef<CExpression> wrapped(fix.PexprLogicalSelect(outer.Value(), truth.Value()));
			CAutoRef<CExpression> alternative(fix.PexprLogicalSelect(wrapped.Value(), predicate.Value()));
			CGroupArray *children = GPOS_NEW(mp) CGroupArray(mp);
			children->Append(insert(insert, wrapped.Value())->Pgroup());
			children->Append(insert(insert, predicate.Value())->Pgroup());
			alternative->Pop()->AddRef();
			CGroupExpression *alternate = GPOS_NEW(mp) CGroupExpression(mp,
				alternative->Pop(), children, CXform::ExfInvalid, nullptr, false);
			memo.PgroupInsert(entry->Pgroup(), alternative.Value(), alternate);
			GPOS_UNITTEST_ASSERT(alternate->Pgroup() == entry->Pgroup());
			CAutoRef<CExpressionArray> alternativeBindings(index.PdrgpexprBindings(mp, alternate));
			CDSLRewriteDecision *equivalent = engine->PdecisionEvaluate(mp, rule.Value(), (*alternativeBindings)[0]);
			GPOS_UNITTEST_ASSERT(EdsldecisionReady == equivalent->Status() &&
				marker == markerOf(equivalent));
			GPOS_DELETE(equivalent);
			CDSLRewriteDecision *separate = engine->PdecisionEvaluate(mp, other.Value(), bound);
			GPOS_UNITTEST_ASSERT(EdsldecisionReady == separate->Status() &&
				marker != markerOf(separate));
			GPOS_DELETE(separate);
			previous = marker;
			GPOS_DELETE(again);
			GPOS_DELETE(first);
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresExplicitExistentialApply()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (BOOL negated : {false, true})
	for (ULONG mode = 0; mode < 3; ++mode)
	for (ULONG shape = 0; shape < (mode ? 8U : 5U); ++shape)
	{
		const BOOL derived = 0 != mode;
		const BOOL enclosingScope = derived ? 6 <= shape : 4 == shape;
		const BOOL correlated = 0 != shape;
		const BOOL remainingCorrelation = 1 == shape || 3 <= shape;
		const std::string kind = negated ? "NotExists" : "Exists";
		const std::string apply = negated ? "AntiApply" : "SemiApply";
		const std::string text = derived
			? kind + "(Input<t0>,Filter<p0 a0 a1>(Input<t1>))|" +
			  apply + "<p1 a2 a3 a4>(Input<t2>,Input<t3>)|"
			  "t2 := t0;t3 := t1;p1 := p0;a2 := a1;a3 := a0;"
			  "p2 := Exists(t1);n0 := BoolValue(p2);" +
			  (mode == 2 ? "a5 := ScalarDeps(n0);AttrsIntersect(a4,a5,t0)" : "a4 := ScalarDeps(n0)")
			: 1 == shape
			? kind + "(Input<t0>,Filter<p0 a0 a1>(Filter<p1 a2 a3>(Input<t1>)))|" +
			  apply + "<p2 a4 a5 a6>(Input<t2>,Filter<p3 a7 a8>(Input<t3>))|"
			  "t2 := t0;t3 := t1;p2 := p0;p3 := p1;a4 := a1;a5 := a0;a6 := a3;a7 := a2;a8 := a3"
			: kind + "(Input<t0>,Filter<p0 a0 a1>(Input<t1>))|" +
			  apply + "<p1 a2 a3 a4>(Input<t2>,Input<t3>)|"
			  "t2 := t0;t3 := t1;p1 := p0;a2 := a1;a3 := a0;AttrsEmpty(a4)";
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("explicit_apply_left", 2, &lc);
		CExpression *right = fix.PexprLogicalGet("explicit_apply_right", 2, &rc);
		if (5 == shape)
		{
			// The fixed slice covers this entire input, even after filtering.
			rc->AddRef();
			right->Release();
			auto *row = GPOS_NEW(mp) IDatumArray(mp);
			for (ULONG i = 0; i < rc->Size(); ++i)
				row->Append(fix.Pmda()->PtMDType<IMDTypeInt4>()->CreateInt4Datum(mp, 1, false));
			auto *rows = GPOS_NEW(mp) IDatum2dArray(mp);
			rows->Append(row);
			right = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(mp, rc, rows));
		}
		CExpression *on = fix.PexprEqPred((*rc)[0], correlated ? (*lc)[0] : (*rc)[1]);
		CExpression *residual = fix.PexprEqPred((*rc)[1],
			enclosingScope ? fix.PcrCreateInt4("enclosing_query") : (*lc)[1]);
		if (7 == shape)
		{
			CExpression *local = fix.PexprEqPred((*rc)[1], (*lc)[1]);
			CExpression *both = CPredicateUtils::PexprConjunction(mp, residual, local);
			residual->Release(); local->Release(); residual = both;
		}
		CExpression *input = remainingCorrelation ? fix.PexprLogicalSelect(right, residual) : right;
		if (!remainingCorrelation) input->AddRef();
		// Correlation can be hidden under any Input subtree, not just a Filter.
		if (derived && 4 == shape) input = CUtils::PexprAddProjection(mp, input, CUtils::PexprScalarConstInt4(mp, 7));
		if (5 == shape) input = CUtils::PexprLimit(mp, input, 0, 1);
		CExpression *filtered = fix.PexprLogicalSelect(input, on);
		COperator *op = negated
			? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
			: GPOS_NEW(mp) CScalarSubqueryExists(mp);
		CExpression *predicate = GPOS_NEW(mp) CExpression(mp, op, filtered);
		CExpression *source = fix.PexprLogicalSelect(left, predicate);
		CDSLMatcher matcher(mp, rule);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLConstraintChecker checker(mp);
		CDSLInstantiator inst(mp);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model) &&
			checker.FCheck(rule, model);
		CExpression *target = matched ? inst.PexprInstantiate(rule, model) : nullptr;
		if ((!derived && 3 == shape) || (mode == 1 && enclosingScope))
		{
			// An Input placeholder may hide correlation: declaring an empty
			// set must not erase actual references in the remaining subtree.
			// Conversely, enclosing-scope references are not current-left
			// correlations; a derived superset must also be rejected.
			ok &= matched && nullptr == target;
		}
		else if (nullptr == target)
		{
			GPOS_TRACE_FORMAT("Explicit Apply negated=%d correlated=%d matched=%d", negated, correlated, matched);
			ok = false;
		}
		else
		{
			CLogicalApply *built = CLogicalApply::PopConvert(target->Pop());
			auto check = [&](BOOL valid, const CHAR *step) {
				if (!valid) GPOS_TRACE_FORMAT("Explicit Apply negated=%d correlated=%d check=%s", negated, correlated, step);
				ok &= valid;
			};
			check((negated ? COperator::EopLogicalLeftAntiSemiApply :
				COperator::EopLogicalLeftSemiApply) == built->Eopid() &&
				(nullptr == built->PdrgPcrInner() || 0 == built->PdrgPcrInner()->Size()) &&
				COperator::EopSentinel == built->EopidOriginSubq() &&
				(*target)[0] == left && (*target)[2]->Matches(on) &&
				source->DeriveOutputColumns()->Equals(target->DeriveOutputColumns()), "operator/left/ON/output");
			check((*target)[1]->Matches(input), "complete right input");
			check(source->DeriveOuterReferences()->Equals(target->DeriveOuterReferences()), "enclosing references");
			// Ordinary existential Apply has no scalar result metadata to remap.
			UlongToColRefMap *mapping = GPOS_NEW(mp) UlongToColRefMap(mp);
			CExpression *copy = target->PexprCopyWithRemappedColumns(mp, mapping, false);
			check(copy->Matches(target), "copy");
			copy->Release();
			mapping->Release();
			// A newly built ordinary Apply remains consumable by another typed
			// rule; missing scalar-result metadata must not break a rule chain.
			const std::string nextText = apply + "<p0 a0 a1 a2>(Input<t0>,Input<t1>)|" +
				apply + "<Not(Not(p0)) a3 a4 a5>(Input<t2>,Input<t3>)|"
				"t2 := t0;t3 := t1;a3 := a0;a4 := a1;a5 := a2";
			CDSLRule *next = CDSLRuleParser::PdslruleParse(mp, nextText.c_str(), "EQ", &error);
			GPOS_UNITTEST_ASSERT(nullptr != next);
			CDSLModel *nextModel = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher nextMatcher(mp, next);
			CDSLInstantiator nextInst(mp);
			const BOOL nextMatched = nextMatcher.FMatch(next->PfragSrc()->PopRoot(), target, nextModel) &&
				checker.FCheck(next, nextModel);
			CExpression *nextTarget = nextMatched ? nextInst.PexprInstantiate(next, nextModel) : nullptr;
			check(nullptr != nextTarget && nextTarget->Pop()->Matches(target->Pop()), "second rule");
			CRefCount::SafeRelease(nextTarget);
			nextModel->Release(); next->Release();
		}
		CRefCount::SafeRelease(target);
		model->Release(); source->Release(); predicate->Release(); input->Release();
		residual->Release(); on->Release(); right->Release(); left->Release(); rule->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresCompleteExistentialApply()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL negated : {false, true})
	for (ULONG shape = 0; shape < 7; ++shape)
	{
		const std::string apply = negated ? "AntiApply" : "SemiApply";
		const std::string pred = negated ? "Not(Exists(t1))" : "Exists(t1)";
		const std::string text = "Filter<" + pred + " a0 a1>(Input<t0>)|" +
			apply + "(Input<t2>,Input<t3>)|t2 := t0;t3 := t1";
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("complete_apply_left", 2, &lc);
		CExpression *right = fix.PexprLogicalGet("complete_apply_right", 2, &rc);
		if (shape >= 4)
		{
			right->Release();
			IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
			if (shape != 4) rows->Append(GPOS_NEW(mp) IDatumArray(mp));
			right = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp)
				CLogicalConstTableGet(mp, GPOS_NEW(mp) CColRefArray(mp), rows));
			if (shape == 6)
			{
				CExpression *condition = fix.PexprEqPred((*lc)[0], (*lc)[1]);
				CExpression *filtered = fix.PexprLogicalSelect(right, condition);
				condition->Release(); right->Release(); right = filtered;
			}
		}
		else if (shape)
		{
			CExpression *condition = fix.PexprEqPred((*rc)[0],
				3 == shape ? fix.PcrCreateInt4("enclosing_query") : (*lc)[0]);
			CExpression *filtered = fix.PexprLogicalSelect(right, condition);
			condition->Release(); right->Release(); right = filtered;
		}
		if (2 == shape)
			right = CUtils::PexprAddProjection(mp, right, CUtils::PexprScalarConstInt4(mp, 7));
		if (3 == shape) right = CUtils::PexprLimit(mp, right, 0, 1);
		COperator *op = negated
			? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
			: GPOS_NEW(mp) CScalarSubqueryExists(mp);
		right->AddRef();
		CExpression *predicate = GPOS_NEW(mp) CExpression(mp, op, right);
		CExpression *source = fix.PexprLogicalSelect(left, predicate);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		CDSLConstraintChecker checker(mp);
		CDSLInstantiator inst(mp);
		GPOS_UNITTEST_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(checker.FCheck(rule, model));
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_UNITTEST_ASSERT(nullptr != target);
		GPOS_UNITTEST_ASSERT(target->Pop()->Eopid() == (negated
			? COperator::EopLogicalLeftAntiSemiApply : COperator::EopLogicalLeftSemiApply));
		GPOS_UNITTEST_ASSERT((*target)[0] == left && CUtils::FScalarConstTrue((*target)[2]));
		if (shape < 4) GPOS_UNITTEST_ASSERT((*target)[1] == (2 == shape ? (*right)[0] : right));
		else
		{
			// A witness column must not replace the zero-column input or
			// turn its empty bag into a row. Correlation stays inside it.
			CExpression *witness = (*target)[1];
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalProject == witness->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT((*witness)[0] == right && 1 == (*witness)[1]->Arity());
			GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*(*(*witness)[1])[0])[0]));
			GPOS_UNITTEST_ASSERT(1 == witness->DeriveOutputColumns()->Size());
		}
		GPOS_UNITTEST_ASSERT(source->DeriveOutputColumns()->Equals(target->DeriveOutputColumns()));
		GPOS_UNITTEST_ASSERT(source->DeriveOuterReferences()->Equals(target->DeriveOuterReferences()));
		const std::string nextText = apply + "(Input<t0>,Input<t1>)|" +
			apply + "(Input<t2>,Input<t3>)|t2 := t0;t3 := t1";
		CDSLRule *next = CDSLRuleParser::PdslruleParse(mp, nextText.c_str(), "EQ", &error);
		GPOS_UNITTEST_ASSERT(nullptr != next);
		CDSLModel *nextModel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher nextMatcher(mp, next);
		GPOS_UNITTEST_ASSERT(nextMatcher.FMatch(next->PfragSrc()->PopRoot(), target, nextModel));
		GPOS_UNITTEST_ASSERT(checker.FCheck(next, nextModel));
		CAutoRef<CExpression> replay(inst.PexprInstantiate(next, nextModel));
		GPOS_UNITTEST_ASSERT(nullptr != replay.Value());
		if (shape < 4) GPOS_UNITTEST_ASSERT((*replay)[1] == (*target)[1]);
		else
		{
			CExpression *witness = (*replay)[1];
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalProject == witness->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT((*witness)[0] == right && 1 == (*witness)[1]->Arity());
			GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*(*(*witness)[1])[0])[0]));
		}
		CExpression *applyInput = (*target)[1];
		// A non-TRUE ON must not be silently discarded by the zero-symbol form.
		left->AddRef(); applyInput->AddRef(); target->Pop()->AddRef();
		CExpression *wrong = GPOS_NEW(mp) CExpression(mp, target->Pop(), left, applyInput,
			CUtils::PexprScalarConstBool(mp, false));
		GPOS_UNITTEST_ASSERT(!nextMatcher.FMatch(next->PfragSrc()->PopRoot(), wrong, nextModel));
		wrong->Release();
		// TRUE alone is insufficient: quantified/scalar carrier metadata is not
		// interchangeable with an existential Apply's execution contract.
		left->AddRef(); applyInput->AddRef();
		wrong = negated
			? CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApply>(mp, left, applyInput,
				applyInput->DeriveOutputColumns()->PcrFirst(), COperator::EopScalarSubqueryAll)
			: CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(mp, left, applyInput,
				applyInput->DeriveOutputColumns()->PcrFirst(), COperator::EopScalarSubqueryAny);
		GPOS_UNITTEST_ASSERT(!nextMatcher.FMatch(next->PfragSrc()->PopRoot(), wrong, nextModel));
		wrong->Release(); nextModel->Release(); next->Release(); target->Release();
		model->Release(); source->Release(); predicate->Release();
		right->Release(); left->Release(); rule->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresTypedDistinctExistence()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (BOOL negated : {false, true})
	for (BOOL wrapped : {false, true})
	for (BOOL removeProjection : {false, true})
	for (ULONG shape = 0; shape < 6; ++shape)
	{
		const std::string op = negated ? "NotExists" : "Exists";
		const std::string src = op + "(Input<t0>,Proj*<a0 s0>(Input<t1>))";
		const std::string dst = op + (removeProjection
			? "(Input<t2>,Input<t3>)" : "(Input<t2>,Proj<a1 s1>(Input<t3>))");
		const std::string text = (wrapped
			? "Filter<p2 a2>(" + src + ")|Filter<p3 a3>(" + dst + ")"
			: src + "|" + dst) + "|AttrsSub(a0,t1);t2 := t0;t3 := t1" +
			(removeProjection ? "" : ";a1 := a0;s1 := s0") +
			(wrapped ? ";p3 := p2;a3 := a2" : "");
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error, EDslSyntax::V2);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *columns = nullptr;
		CExpression *outer = fix.PexprLogicalGet("typed_exists_outer", 2);
		CExpression *input = fix.PexprLogicalGet("typed_exists_inner", 2, &columns);
		CColRefArray *group = GPOS_NEW(mp) CColRefArray(mp);
		group->Append((*columns)[0]);
		CExpression *inner = fix.PexprLogicalGbAgg(input, group);
		group->Release();
		if (1 <= shape && shape <= 3)
			inner = CUtils::PexprLimit(mp, inner, 3 == shape ? 1 : 0, 2 == shape ? 0 : 1);
		const auto origin = 5 == shape ? COperator::EopScalarSubqueryAny :
			negated ? COperator::EopScalarSubqueryNotExists : COperator::EopScalarSubqueryExists;
		CExpression *source = negated
			? CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApply>(mp, outer, inner, (*columns)[0], origin)
			: CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(mp, outer, inner, (*columns)[0], origin);
		if (4 == shape)
		{
			source->Pop()->AddRef(); outer->AddRef(); inner->AddRef();
			CExpression *wrong = GPOS_NEW(mp) CExpression(mp, source->Pop(), outer, inner,
				CUtils::PexprScalarConstBool(mp, false));
			source->Release(); source = wrong;
		}
		if (wrapped)
			source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), source,
				CUtils::PexprScalarConstBool(mp, true));
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL expected = 0 == shape || (!negated && 1 == shape);
		const BOOL matched = CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model);
		if (expected != matched)
			GPOS_TRACE_FORMAT("typed existential carrier negated=%d shape=%lu matched=%d", negated, shape, matched);
		ok &= expected == matched;
		CDSLRulePrefixIndex index(mp);
		index.Insert(rule, 0, source->Pop()->Eopid());
		CAutoRef<CDSLRuleArray> candidates(index.PdrgpruleCandidates(mp, source));
		if (!wrapped || matched)
			GPOS_UNITTEST_ASSERT(candidates->Size() == ULONG(expected));
		if (matched)
		{
			ok &= CDSLConstraintChecker(mp).FCheck(rule, model);
			CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
			CExpression *exists = nullptr != target && wrapped ? (*target)[0] : target;
			const BOOL constructed = nullptr != exists && COperator::EopLogicalSelect == exists->Pop()->Eopid() &&
				(*(*exists)[1])[0] == input;
			if (!constructed)
				GPOS_TRACE_FORMAT("typed existential carrier negated=%d shape=%lu target=%p", negated, shape, target);
			ok &= constructed;
			CRefCount::SafeRelease(target);
		}
		model->Release(); source->Release(); input->Release(); rule->Release();
	}
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresSubquerySimplificationAlternatives()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (BOOL project : {false, true})
	for (ULONG kind = 0; kind < 4; ++kind)
	{
		CColRefArray *outerCols = nullptr, *innerCols = nullptr;
		CAutoRef<CExpression> outer(fix.PexprLogicalGet("simplify_outer", 1, &outerCols));
		CAutoRef<CExpression> inner(fix.PexprLogicalGet("simplify_inner", 1, &innerCols));
		CAutoRef<CExpression> eq(fix.PexprEqPred((*outerCols)[0], (*innerCols)[0]));
		CAutoRef<CExpression> correlated(fix.PexprLogicalSelect(inner.Value(), eq.Value()));
		CExpression *scalar = nullptr;
		if (kind == 0)
		{
			// Scalar-only inputs must not emit normalized copies of themselves.
			correlated->AddRef();
			scalar = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarNullTest(mp),
				GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, (*innerCols)[0], false, false),
					correlated.Value()));
		}
		if (kind & 1)
		{
			correlated->AddRef();
			scalar = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubqueryExists(mp), correlated.Value());
		}
		if (kind & 2)
		{
			CScalarCmp *cmp = CScalarCmp::PopConvert(eq->Pop());
			cmp->MdIdOp()->AddRef();
			correlated->AddRef();
			CExpression *any = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubqueryAny(mp, cmp->MdIdOp(),
					GPOS_NEW(mp) CWStringConst(mp, cmp->Pstr()->GetBuffer()), (*innerCols)[0]),
				correlated.Value(), CUtils::PexprScalarConstInt4(mp, 1));
			scalar = scalar == nullptr ? any : GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd), scalar, any);
		}
		outer->AddRef();
		CAutoRef<CExpression> source(project
			? CUtils::PexprAddProjection(mp, outer.Value(), scalar)
			: CUtils::PexprLogicalSelect(mp, outer.Value(), scalar));
		CAutoRef<CXform> xform(project
			? static_cast<CXform *>(GPOS_NEW(mp) CXformSimplifyProjectWithSubquery(mp))
			: GPOS_NEW(mp) CXformSimplifySelectWithSubquery(mp));
		CAutoRef<CXformContext> context(GPOS_NEW(mp) CXformContext(mp));
		CAutoRef<CXformResult> result(GPOS_NEW(mp) CXformResult(mp));
		xform->Transform(context.Value(), result.Value(), source.Value());
		// Mixed inputs retain all three real choices: EXISTS only, ANY only,
		// and both. A single kind must not be converted twice with fresh columns.
		const ULONG expected = kind == 3 ? 3 : kind == 0 ? 0 : 1;
		GPOS_UNITTEST_ASSERT(result->Size() == expected);
		for (ULONG i = 0; i < result->Size(); ++i)
		{
			CExpression *target = (*result->Pdrgpexpr())[i];
			const ULONG exists = CUtils::UlCountOperator(target, COperator::EopScalarSubqueryExists);
			const ULONG any = CUtils::UlCountOperator(target, COperator::EopScalarSubqueryAny);
			GPOS_UNITTEST_ASSERT(exists == (kind == 3 && i == 1 ? 1 : 0));
			GPOS_UNITTEST_ASSERT(any == (kind == 3 && i == 0 ? 1 : 0));
			if (exists == 0 && any == 0)
			{
				CAutoRef<CXformResult> again(GPOS_NEW(mp) CXformResult(mp));
				xform->Transform(context.Value(), again.Value(), target);
				GPOS_UNITTEST_ASSERT(again->Size() == 0);
			}
		}
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresApplyAccessPaths()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CEngine engine(mp);
	CColRefArray *columns = nullptr;
	auto access = [&](const CHAR *name) {
		CAutoRef<CExpression> get(fix.PexprLogicalGet(name, 2, &columns));
		auto *scan = CLogicalGet::PopConvert(get->Pop());
		columns->AddRef();
		auto *rows = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(
			mp, columns, GPOS_NEW(mp) IDatum2dArray(mp)));
		auto *select = CUtils::PexprLogicalSelect(mp, rows, CUtils::PexprScalarConstBool(mp, true));
		auto *group = engine.PgroupInsert(nullptr, select, CXform::ExfInvalid, nullptr, false);
		scan->Ptabdesc()->AddRef();
		columns->AddRef();
		CAutoRef<CExpression> bitmap(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalBitmapTableGet(mp, scan->Ptabdesc(), select->Pop()->UlOpId(),
				GPOS_NEW(mp) CName(mp, scan->Name()), columns),
			CUtils::PexprScalarConstBool(mp, true), CUtils::PexprScalarConstBool(mp, true)));
		engine.PgroupInsert(group, bitmap.Value(), CXform::ExfSelect2BitmapBoolOp,
			CEngine::PgexprFirst(group), false);
		return select;
	};
	auto *left = access("outer_port");
	auto *right = access("inner_port");
	CAutoRef<CExpression> apply(CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(
		mp, left, right, (*columns)[0], COperator::EopScalarSubqueryExists));
	auto *root = CEngine::PgexprFirst(engine.PgroupInsert(
		nullptr, apply.Value(), CXform::ExfInvalid, nullptr, false));

	CDSLRulePrefixIndex index(mp);
	for (ULONG guarded = 0; guarded < 2; ++guarded)
	{
		std::string text = "SemiApply<p0 a0 a1 a2>(Input<t0>,Input<t1>)|"
			"SemiJoin<p0 a0 a1>(Input<t0>,Input<t1>)|AttrsEmpty(a2);ErrorFree(t1)";
		if (guarded) text += ";ErrorFree(t0)";
		CWStringDynamic error(mp);
		CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error, EDslSyntax::V2));
		GPOS_UNITTEST_ASSERT(rule.Value());
		index.Insert(rule.Value(), guarded, root->Pop()->Eopid());
		CAutoRef<CExpressionArray> bindings(index.PdrgpexprBindings(mp, root));
		// Both inner paths remain visible. One outer guard reopens both outer paths.
		GPOS_UNITTEST_ASSERT(bindings->Size() == (guarded ? 4 : 2));
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresSubquerySimplificationAlternatives),
		GPOS_UNITTEST_FUNC(EresSafeFilterMerge),
		GPOS_UNITTEST_FUNC(EresNestedFilterSplit),
		GPOS_UNITTEST_FUNC(EresIndependentFilterDependencies),
		GPOS_UNITTEST_FUNC(EresApplyAccessPaths),
		GPOS_UNITTEST_FUNC(EresExplicitExistentialApply),
		GPOS_UNITTEST_FUNC(EresCompleteExistentialApply),
		GPOS_UNITTEST_FUNC(EresMemoSubqueryMarkerIdentity),
		GPOS_UNITTEST_FUNC(EresTypedDistinctExistence),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_CorpusAggProjRoundTrip),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_PreApplyCorpusAggProjRoundTrip),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_PreApplyPreservesResidual),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_PreApplyNotExistsDistinctDrop),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_PostApplyNotExistsDistinctDrop),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_ExistsPolarityIsolation),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_PredicateSemiJoinRoundTrip),
		GPOS_UNITTEST_FUNC(
			CDSLExistsTest::EresUnittest_ExpressionDefinedExistence),
		GPOS_UNITTEST_FUNC(CDSLExistsTest::EresUnittest_TypedScalarExists)};
	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_TypedScalarExists()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CWStringDynamic error(mp);
	CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp,
		"Filter<Not(Not(Exists(t1))) a0>(Input<t0>)|"
		"Filter<Exists(t3) a1>(Input<t2>)|t2 := t0;t3 := t1;a1 := a0", "EQ", &error);
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	for (ULONG correlated = 0; correlated < 2; ++correlated)
	{
		CColRefArray *outer_cols = nullptr, *inner_cols = nullptr;
		CExpression *outer = fix.PexprLogicalGet("typed_exists_outer", 2, &outer_cols);
		CExpression *inner = fix.PexprLogicalGet("typed_exists_inner", 2, &inner_cols);
		// The TABLE operand can be a query with outer references, not just a Get.
		CExpression *query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			inner, fix.PexprEqPred((*inner_cols)[0],
				correlated ? (*outer_cols)[0] : (*inner_cols)[1]));
		CExpression *exists = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubqueryExists(mp), query);
		CExpression *source = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
			outer, CUtils::PexprNegate(mp, CUtils::PexprNegate(mp, exists)));
		CDSLMatcher matcher(mp, rule);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model));
		CDSLConstraintChecker checker(mp);
		GPOS_UNITTEST_ASSERT(checker.FCheck(rule, model));
		CDSLInstantiator inst(mp);
		CExpression *target = inst.PexprInstantiate(rule, model);
		GPOS_UNITTEST_ASSERT(nullptr != target && COperator::EopLogicalSelect == target->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT(COperator::EopScalarSubqueryExists == (*target)[1]->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT((*(*target)[1])[0] == query);
		GPOS_UNITTEST_ASSERT(source->DeriveOutputColumns()->Equals(target->DeriveOutputColumns()));
		// The same typed TABLE capture must also feed a relational target Input.
		// Both polarities retain the complete correlated query, not a synthetic Get.
		for (ULONG variant = 0; variant < 4; ++variant)
		{
			const BOOL negated = 0 != variant % 2;
			const BOOL nested = 2 <= variant;
			const CHAR *text = nested ? (negated
				? "Filter<Not(Not(Not(Exists(t1)))) a0>(Input<t0>)|"
				  "NotExists(Input<t2>,Input<t3>)|t2 := t0;t3 := t1"
				: "Filter<Not(Not(Exists(t1))) a0>(Input<t0>)|"
				  "Exists(Input<t2>,Input<t3>)|t2 := t0;t3 := t1") : (negated
				? "Filter<Not(Exists(t1)) a0>(Input<t0>)|"
				  "NotExists(Input<t2>,Input<t3>)|t2 := t0;t3 := t1"
				: "Filter<Exists(t1) a0>(Input<t0>)|"
				  "Exists(Input<t2>,Input<t3>)|t2 := t0;t3 := t1");
			CDSLRule *bridge = CDSLRuleParser::PdslruleParse(mp, text, "EQ", &error);
			GPOS_UNITTEST_ASSERT(nullptr != bridge);
			outer->AddRef();
			exists->AddRef();
			CExpression *predicate = nested
				? CUtils::PexprNegate(mp, CUtils::PexprNegate(mp, exists)) : exists;
			if (negated) predicate = CUtils::PexprNegate(mp, predicate);
			CExpression *bridge_source = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalSelect(mp), outer, predicate);
			CDSLModel *bridge_model = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher bridge_matcher(mp, bridge);
			GPOS_UNITTEST_ASSERT(bridge_matcher.FMatch(bridge->PfragSrc()->PopRoot(), bridge_source, bridge_model));
			GPOS_UNITTEST_ASSERT(checker.FCheck(bridge, bridge_model));
			CDSLInstantiator bridge_inst(mp);
			CExpression *bridge_target = bridge_inst.PexprInstantiate(bridge, bridge_model);
			GPOS_UNITTEST_ASSERT(nullptr != bridge_target);
			GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == bridge_target->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT((negated ? COperator::EopScalarSubqueryNotExists
				: COperator::EopScalarSubqueryExists) == (*bridge_target)[1]->Pop()->Eopid());
			GPOS_UNITTEST_ASSERT((*bridge_target)[0] == outer && (*(*bridge_target)[1])[0] == query);
			GPOS_UNITTEST_ASSERT(source->DeriveOutputColumns()->Equals(bridge_target->DeriveOutputColumns()));
			GPOS_UNITTEST_ASSERT(checker.FCheck(bridge, bridge_model));
			// Compact native NOT EXISTS and explicit NOT(EXISTS) feed the same
			// typed query capture. This is representation matching, not unnesting.
			if (negated && !nested)
			{
				outer->AddRef();
				query->AddRef();
				CExpression *compact = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CLogicalSelect(mp), outer,
					GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryNotExists(mp), query));
				CDSLModel *compact_model = GPOS_NEW(mp) CDSLModel(mp);
				GPOS_UNITTEST_ASSERT(bridge_matcher.FMatch(bridge->PfragSrc()->PopRoot(), compact, compact_model));
				GPOS_UNITTEST_ASSERT(checker.FCheck(bridge, compact_model));
				CDSLInstantiator compact_inst(mp);
				CExpression *compact_target = compact_inst.PexprInstantiate(bridge, compact_model);
				GPOS_UNITTEST_ASSERT(nullptr != compact_target &&
					COperator::EopLogicalSelect == compact_target->Pop()->Eopid() &&
					(*(*compact_target)[1])[0] == query);
				compact_target->Release();
				compact_model->Release();
				compact->Release();
			}
			bridge_target->Release();
			bridge_model->Release();
			bridge_source->Release();
			bridge->Release();
		}
		std::string exported, export_error;
		GPOS_UNITTEST_ASSERT(CDSLPlanTemplate::FSlice(mp, source, "r", {"r/0"}, &exported, &export_error));
		GPOS_UNITTEST_ASSERT(std::string::npos != exported.find("Not(Not(Exists("));
		// Negated/native non-subquery inputs must not masquerade as Exists.
		const CDSLSymbol *exists_symbol = nullptr;
		for (ULONG i = 0; i < rule->Pexprdefs()->UlDefinitions(); ++i)
		{
			const auto *def = rule->Pexprdefs()->PdefAt(i);
			if (EdslexprExists == def->Edslexpr() && CDSLExpressionDefinitions::EMatch == def->Binding())
				exists_symbol = def->PsymOutput();
		}
		GPOS_UNITTEST_ASSERT(nullptr != exists_symbol);
		CDSLModel *conflict = GPOS_NEW(mp) CDSLModel(mp);
		conflict->FBind(rule->Pexprdefs()->Pdef(exists_symbol)->PsymOperand(0), outer);
		GPOS_UNITTEST_ASSERT(!matcher.FMatchExpression(exists_symbol, exists, conflict));
		conflict->Release();
		CDSLRule *opaque = CDSLRuleParser::PdslruleParse(mp,
			"Filter<p0 a0>(Input<t0>)|Filter<Not(Not(p0)) a1>(Input<t1>)|"
			"t1 := t0;a1 := a0", "EQ", &error);
		GPOS_UNITTEST_ASSERT(nullptr != opaque);
		CDSLModel *opaque_model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher opaque_matcher(mp, opaque);
		GPOS_UNITTEST_ASSERT(opaque_matcher.FMatch(opaque->PfragSrc()->PopRoot(), source, opaque_model));
		CDSLInstantiator opaque_inst(mp);
		CExpression *opaque_target = opaque_inst.PexprInstantiate(opaque, opaque_model);
		GPOS_UNITTEST_ASSERT(nullptr != opaque_target && COperator::EopLogicalSelect == opaque_target->Pop()->Eopid());
		// Adding double negation preserves the complete captured predicate, not
		// merely the subquery's base relation or an implicit Apply conversion.
		GPOS_UNITTEST_ASSERT((*(*(*opaque_target)[1])[0])[0] == (*source)[1]);
		opaque_target->Release();
		opaque_model->Release();
		opaque->Release();
		query->AddRef();
		CExpression *wrong[] = {
			CUtils::PexprScalarConstBool(mp, false),
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryNotExists(mp), query)};
		for (CExpression *value : wrong)
		{
			CDSLModel *rejected = GPOS_NEW(mp) CDSLModel(mp);
			GPOS_UNITTEST_ASSERT(!matcher.FMatchExpression(exists_symbol, value, rejected));
			rejected->Release();
			if (COperator::EopScalarSubqueryNotExists == value->Pop()->Eopid())
			{
				CDSLRule *negated = CDSLRuleParser::PdslruleParse(mp,
					"Filter<Not(Exists(t1)) a0>(Input<t0>)|"
					"Filter<Not(Not(Not(Exists(t1)))) a1>(Input<t2>)|t2 := t0;a1 := a0", "EQ", &error);
				GPOS_UNITTEST_ASSERT(nullptr != negated);
				outer->AddRef();
				value->AddRef();
				CExpression *negative_source = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CLogicalSelect(mp), outer, value);
				CDSLModel *negative_model = GPOS_NEW(mp) CDSLModel(mp);
				CDSLMatcher negative_matcher(mp, negated);
				GPOS_UNITTEST_ASSERT(negative_matcher.FMatch(negated->PfragSrc()->PopRoot(), negative_source, negative_model));
				CDSLInstantiator negative_inst(mp);
				CExpression *negative_target = negative_inst.PexprInstantiate(negated, negative_model);
				GPOS_UNITTEST_ASSERT(nullptr != negative_target);
				CExpression *predicate = (*negative_target)[1];
				for (ULONG i = 0; i < 3; ++i)
				{
					GPOS_UNITTEST_ASSERT(CUtils::FScalarBoolOp(predicate, CScalarBoolOp::EboolopNot));
					predicate = (*predicate)[0];
				}
				GPOS_UNITTEST_ASSERT(COperator::EopScalarSubqueryExists == predicate->Pop()->Eopid() && (*predicate)[0] == query);
				negative_target->Release();
				negative_model->Release();
				negative_source->Release();
				negated->Release();
			}
			value->Release();
		}
		target->Release();
		model->Release();
		source->Release();
	}
	rule->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_ExpressionDefinedExistence()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	for (ULONG ul = 0; ul < 2; ul++)
	for (ULONG shape = 0; shape < 4; shape++)
	{
		const BOOL fNegated = 1 == ul;
		CColRefArray *outerCols = nullptr, *innerCols = nullptr;
		CExpression *pexprOuter = fix.PexprLogicalGet(
			fNegated ? "expression_not_exists_outer" : "expression_exists_outer",
			2, &outerCols);
		CExpression *pexprInner = fix.PexprLogicalGet(
			fNegated ? "expression_not_exists_inner" : "expression_exists_inner",
			2, &innerCols);
		if (1 == shape)
			pexprInner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp),
				pexprInner, fix.PexprEqPred((*innerCols)[0], (*outerCols)[0]));
		else if (2 == shape)
			pexprInner = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalLimit(mp, GPOS_NEW(mp) COrderSpec(mp), true, true, false),
				pexprInner, CUtils::PexprScalarConstInt8(mp, 0), CUtils::PexprScalarConstInt8(mp, 1));
		else if (3 == shape)
			pexprInner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), pexprInner);
		COperator *popScalar =
			fNegated
				? static_cast<COperator *>(
					  GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
				: static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryExists(mp));
		CExpression *pexprPredicate =
			GPOS_NEW(mp) CExpression(mp, popScalar, pexprInner);
		CExpression *pexprSource = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter, pexprPredicate);

		CWStringDynamic strErr(mp);
		CDSLRule *prule = CDSLRuleParser::PdslruleParse(
			mp, fNegated ? GPOPT_DSL_EXPRESSION_DEFINED_NOT_EXISTS_RULE
							 : GPOPT_DSL_EXPRESSION_DEFINED_EXISTS_RULE,
			"EQ", &strErr);
		GPOS_UNITTEST_ASSERT(nullptr != prule);
		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		GPOS_UNITTEST_ASSERT(
			matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource, pmodel));
		CDSLConstraintChecker checker(mp);
		const auto *definition = prule->Pexprdefs()->Pdef(
			(*prule->PfragSrc()->PopRoot()->Pdrgpsym())[0]);
		if (fNegated)
			definition = prule->Pexprdefs()->Pdef(definition->PsymOperand(0));
		const CDSLSymbol *input = definition->PsymOperand(0);
		// Typed matching owns extraction; malformed/opposite predicates and
		// conflicting prior captures must fail before target construction.
		for (ULONG bad = 0; bad < 5; ++bad)
		{
			CDSLModel *rejected = GPOS_NEW(mp) CDSLModel(mp);
			CExpression *candidate = nullptr;
			if (0 == bad)
			{
				pexprOuter->AddRef();
				candidate = pexprOuter;
			}
			else if (3 == bad)
			{
				rejected->FBind(input, pexprOuter);
				pexprSource->AddRef();
				candidate = pexprSource;
			}
			else
			{
				CExpression *predicate = CUtils::PexprScalarConstBool(mp, true);
				if (1 != bad)
				{
					const BOOL negate = 4 == bad ? fNegated : !fNegated;
					COperator *op =
						negate ? static_cast<COperator *>(
									 GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
							   : static_cast<COperator *>(
									 GPOS_NEW(mp) CScalarSubqueryExists(mp));
					if (2 == bad)
					{
						predicate->Release();
						pexprInner->AddRef();
						predicate = pexprInner;
					}
					predicate = GPOS_NEW(mp) CExpression(mp, op, predicate);
				}
				pexprOuter->AddRef();
				candidate = GPOS_NEW(mp) CExpression(
					mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter, predicate);
			}
			GPOS_UNITTEST_ASSERT(!matcher.FMatch(prule->PfragSrc()->PopRoot(),
												 candidate, rejected));
			GPOS_UNITTEST_ASSERT(rejected->PexprTable(input) ==
								 (3 == bad ? pexprOuter : nullptr));
			candidate->Release();
			rejected->Release();
		}
		GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
		GPOS_UNITTEST_ASSERT(pmodel->PexprTable(input) == pexprInner);

		CDSLInstantiator instantiator(mp);
		CExpression *pexprTarget = instantiator.PexprInstantiate(prule, pmodel);
		GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
		const auto expectedApply = (3 == shape)
			? (fNegated ? COperator::EopLogicalLeftAntiSemiCorrelatedApply : COperator::EopLogicalLeftSemiCorrelatedApply)
			: (fNegated ? COperator::EopLogicalLeftAntiSemiApply : COperator::EopLogicalLeftSemiApply);
		GPOS_UNITTEST_ASSERT(expectedApply == pexprTarget->Pop()->Eopid());
		GPOS_UNITTEST_ASSERT((fNegated ? COperator::EopScalarSubqueryNotExists
							  : COperator::EopScalarSubqueryExists) ==
					dynamic_cast<CLogicalApply *>(pexprTarget->Pop())
						->EopidOriginSubq());
		GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
			pexprTarget->DeriveOutputColumns()));

		// Typed construction preserves the full scalar query, including
		// correlation and demand-sensitive operators. An existential target stays
		// scalar; lowering to Apply must be explicit as in the rule above.
		CDSLRule *typed = CDSLRuleParser::PdslruleParse(mp, fNegated
			? "Filter<Not(Exists(t1)) a0>(Input<t0>)|NotExists(Input<t2>,Input<t3>)|t2 := t0;t3 := t1"
			: "Filter<Exists(t1) a0>(Input<t0>)|Exists(Input<t2>,Input<t3>)|t2 := t0;t3 := t1", "EQ", &strErr);
		GPOS_UNITTEST_ASSERT(nullptr != typed);
		CDSLModel *typedModel = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, typed).FMatch(typed->PfragSrc()->PopRoot(), pexprSource, typedModel));
		GPOS_UNITTEST_ASSERT(checker.FCheck(typed, typedModel));
		CDSLInstantiator typedInst(mp);
		CExpression *typedTarget = typedInst.PexprInstantiate(typed, typedModel);
		GPOS_UNITTEST_ASSERT(nullptr != typedTarget && typedTarget->Matches(pexprSource));
		GPOS_UNITTEST_ASSERT((*(*typedTarget)[1])[0] == pexprInner);
		typedTarget->Release();
		typedModel->Release();
		typed->Release();

		pexprTarget->Release();
		pmodel->Release();
		prule->Release();
		pexprSource->Release();
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_PredicateSemiJoinRoundTrip()
{
	const CHAR *rules[] = {
		GPOPT_DSL_PREDICATE_EXISTS_IDENTITY_RULE,
		"Exists<p0 a0 a1>(Input<t0>,Input<t1>)|"
		"Exists<p1 a2 a3>(Input<t2>,Input<t3>)|"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);t2 := t0;t3 := t1;"
		"p1 := p0;a2 := a0;a3 := a1",
		"Proj*<a6 s0>(Exists<p0 a0 a1>(Input<t0>,Input<t1>))|"
		"Proj*<a7 s1>(Exists<p1 a2 a3>(Input<t2>,Input<t3>))|"
		"AttrsSub(a0,t0);AttrsSub(a1,t1);t2 := t0;t3 := t1;"
		"p1 := p0;a2 := a0;a3 := a1;a7 := a6;s1 := s0"};
	// Target aliases preserve the predicate-only source domain. Equality keys
	// belong to InSubFilter; SemiJoin explicitly captures a complete ON.
	for (ULONG mode = 0; mode < 7; ++mode)
	{
		const BOOL nested = mode >= 2;
		CAutoMemoryPool amp;
		CMemoryPool *mp = amp.Pmp();
		CDSLTestFixture fix(mp);

		CColRefArray *pdrgpcrOuter = nullptr;
		CColRefArray *pdrgpcrInner = nullptr;
		CExpression *pexprOuter =
			fix.PexprLogicalGet("predicate_exists_outer", 2, &pdrgpcrOuter);
		CExpression *pexprInner =
			fix.PexprLogicalGet("predicate_exists_inner", 2, &pdrgpcrInner);
		CExpression *pexprPred = mode == 3 || mode == 4 || mode == 6
			? CUtils::PexprScalarEqCmp(mp, (*pdrgpcrOuter)[1], (*pdrgpcrInner)[1])
			: fix.PexprPredAtom(mode == 5 ? fix.PcrCreateInt4("outside") : (*pdrgpcrOuter)[1]);
		if (mode == 4)
		{
			CExpression *atom = fix.PexprPredAtom((*pdrgpcrOuter)[0]);
			CExpression *both = CPredicateUtils::PexprConjunction(mp, pexprPred, atom);
			pexprPred->Release();
			atom->Release();
			pexprPred = both;
		}
		if (mode == 6)
			pexprPred = CUtils::PexprNegate(mp, pexprPred);
		CExpression *pexprSemiJoin =
			CUtils::PexprLogicalJoin<CLogicalLeftSemiJoin>(
				mp, pexprOuter, pexprInner, pexprPred);
		CExpression *source = pexprSemiJoin;
		if (nested)
			source = fix.PexprLogicalGbAgg(pexprSemiJoin, pdrgpcrOuter);
		else
			source->AddRef();

		CWStringDynamic strErr(mp);
		CDSLRule *prule =
			CDSLRuleParser::PdslruleParse(mp, rules[nested ? 2 : mode], "EQ", &strErr);
		if (nullptr == prule)
		{
			source->Release();
			pexprSemiJoin->Release();
			return GPOS_FAILED;
		}

		CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, prule);
		CExpression *pexprTarget = nullptr;
		GPOS_RESULT eres = GPOS_OK;
		const BOOL matched = matcher.FMatch(prule->PfragSrc()->PopRoot(), source, pmodel);
		const BOOL expected = mode < 3 || mode == 6;
		if (matched != expected)
		{
			eres = GPOS_FAILED;
		}
		else if (matched)
		{
			CDSLRulePrefixIndex index(mp);
			index.Insert(prule, 0, source->Pop()->Eopid());
			CDSLRuleArray *candidates = index.PdrgpruleCandidates(mp, source);
			const BOOL indexed =
				candidates->Size() == 1 && (*candidates)[0] == prule;
			candidates->Release();
			if (!indexed)
				eres = GPOS_FAILED;
			CDSLInstantiator inst(mp);
			pexprTarget = inst.PexprInstantiate(prule, pmodel);
			CExpression *targetSemi = nested && nullptr != pexprTarget
										  ? (*pexprTarget)[0]
										  : pexprTarget;
			if (nullptr == pexprTarget ||
				COperator::EopLogicalLeftSemiJoin !=
					targetSemi->Pop()->Eopid() ||
				!(*targetSemi)[2]->Matches((*pexprSemiJoin)[2]))
			{
				eres = GPOS_FAILED;
			}
		}
		if (mode >= 3)
		{
			CDSLRule *legacy = CDSLRuleParser::PdslruleParse(mp,
				GPOPT_DSL_PREDICATE_EXISTS_IDENTITY_RULE, "EQ", &strErr);
			CDSLModel *legacyModel = GPOS_NEW(mp) CDSLModel(mp);
			GPOS_UNITTEST_ASSERT(nullptr != legacy);
			GPOS_UNITTEST_ASSERT(expected == CDSLMatcher(mp, legacy).FMatch(
				legacy->PfragSrc()->PopRoot(), pexprSemiJoin, legacyModel));
			legacyModel->Release();
			legacy->Release();
		}

		CRefCount::SafeRelease(pexprTarget);
		pmodel->Release();
		prule->Release();
		source->Release();
		pexprSemiJoin->Release();
		if (eres != GPOS_OK)
			return eres;
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_CorpusAggProjRoundTrip()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	// Outer child: genuine Global GbAgg, group c0 and MAX(c1).
	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuterGet =
		fix.PexprLogicalGet("exists_outer", 2, &pdrgpcrOuter);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrOuter)[0]);
	CColRef *pcrMax = fix.PcrCreateInt4("exists_max");
	CExpression *pexprAgg = fix.PexprLogicalGbAgg(
		pexprOuterGet, pdrgpcrGroup, pcrMax, (*pdrgpcrOuter)[1]);
	pdrgpcrGroup->Release();

	// Inner child: Proj, wrapped in the exact LIMIT 1 inserted by ORCA for an
	// uncorrelated EXISTS.
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("exists_inner", 2, &pdrgpcrInner);
	CColRefArray *pdrgpcrProjected = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProjected->Append((*pdrgpcrInner)[0]);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprInnerGet, pdrgpcrProjected);
	pdrgpcrProjected->Release();
	CColRef *pcrExistsCheck =
		pexprProject->DeriveOutputColumns()->PcrFirst();
	CExpression *pexprLimit = CUtils::PexprLimit(mp, pexprProject, 0, 1);
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(
			mp, pexprAgg, pexprLimit, pcrExistsCheck,
			COperator::EopScalarSubqueryExists);

	CWStringDynamic strErr(mp);
	CDSLRule *prule = CDSLRuleParser::PdslruleParse(
		mp, GPOPT_DSL_CORPUS_EXISTS_AGG_PROJ_RULE, "EQ", &strErr);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApply ==
				prule->EopidSrcRoot());

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));

	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApply ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == (*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLimit == (*pexprTarget)[1]->Pop()->Eopid());
	// EXISTS does not observe target-list values, so an ordinary scalar Project
	// is removed before the Limit carrier is constructed.
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGet ==
				(*(*pexprTarget)[1])[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*pexprTarget)[2]));
	GPOS_UNITTEST_ASSERT(COperator::EopScalarSubqueryExists ==
				dynamic_cast<CLogicalApply *>(pexprTarget->Pop())
					->EopidOriginSubq());
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprOuterGet->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_PreApplyCorpusAggProjRoundTrip()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuterGet =
		fix.PexprLogicalGet("exists_preapply_outer", 2, &pdrgpcrOuter);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrOuter)[0]);
	CColRef *pcrMax = fix.PcrCreateInt4("exists_preapply_max");
	CExpression *pexprAgg = fix.PexprLogicalGbAgg(
		pexprOuterGet, pdrgpcrGroup, pcrMax, (*pdrgpcrOuter)[1]);
	pdrgpcrGroup->Release();

	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("exists_preapply_inner", 2, &pdrgpcrInner);
	CColRefArray *pdrgpcrProjected = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProjected->Append((*pdrgpcrInner)[0]);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprInnerGet, pdrgpcrProjected);
	pdrgpcrProjected->Release();

	CExpression *pexprScalarExists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), pexprProject);
	CExpression *pexprSource = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprAgg, pexprScalarExists);

	CWStringDynamic strErr(mp);
	CDSLRule *prule = CDSLRuleParser::PdslruleParse(
		mp, GPOPT_DSL_CORPUS_EXISTS_AGG_PROJ_RULE, "EQ", &strErr);
	GPOS_UNITTEST_ASSERT(nullptr != prule);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));

	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApply ==
				pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg == (*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLimit == (*pexprTarget)[1]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGet ==
				(*(*pexprTarget)[1])[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*pexprTarget)[2]));
	GPOS_UNITTEST_ASSERT(COperator::EopScalarSubqueryExists ==
				dynamic_cast<CLogicalApply *>(pexprTarget->Pop())
					->EopidOriginSubq());
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprOuterGet->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_PreApplyPreservesResidual()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuterGet =
		fix.PexprLogicalGet("exists_residual_outer", 2, &pdrgpcrOuter);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrOuter)[0]);
	CColRef *pcrMax = fix.PcrCreateInt4("exists_residual_max");
	CExpression *pexprAgg = fix.PexprLogicalGbAgg(
		pexprOuterGet, pdrgpcrGroup, pcrMax, (*pdrgpcrOuter)[1]);
	pdrgpcrGroup->Release();

	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("exists_residual_inner", 2, &pdrgpcrInner);
	CColRefArray *pdrgpcrProjected = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrProjected->Append((*pdrgpcrInner)[0]);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprInnerGet, pdrgpcrProjected);
	pdrgpcrProjected->Release();

	CExpression *pexprResidual = fix.PexprPredAtom(pcrMax);
	CExpression *pexprScalarExists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), pexprProject);
	CExpressionArray *pdrgpexprConj = GPOS_NEW(mp) CExpressionArray(mp);
	pdrgpexprConj->Append(pexprResidual);
	pdrgpexprConj->Append(pexprScalarExists);
	CExpression *pexprPred =
		CPredicateUtils::PexprConjunction(mp, pdrgpexprConj);
	CExpression *pexprSource = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprAgg, pexprPred);

	CWStringDynamic strErr(mp);
	CDSLRule *prule = CDSLRuleParser::PdslruleParse(
		mp, GPOPT_DSL_CORPUS_EXISTS_AGG_PROJ_RULE, "EQ", &strErr);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	// The sibling predicate is part of the matched Agg's HAVING binding,
	// so it survives target construction without an unscoped residual slot.

	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftSemiApply ==
				pexprTarget->Pop()->Eopid());
	// Normalization pushes an outer-only sibling predicate below SemiApply. It
	// must remain attached to the outer Agg rather than being discarded.
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect ==
				(*pexprTarget)[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalGbAgg ==
				(*(*pexprTarget)[0])[0]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT((*(*pexprTarget)[0])[1]->Matches(pexprResidual));
	GPOS_UNITTEST_ASSERT(pexprSource->DeriveOutputColumns()->Equals(
		pexprTarget->DeriveOutputColumns()));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprOuterGet->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_PreApplyNotExistsDistinctDrop()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("not_exists_pre_outer", 2, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("not_exists_pre_inner", 2, &pdrgpcrInner);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInner)[0]);
	CExpression *pexprDistinct =
		fix.PexprLogicalGbAgg(pexprInnerGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();
	CExpression *pexprNotExists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryNotExists(mp), pexprDistinct);
	CExpression *pexprSource = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter, pexprNotExists);

	CWStringDynamic strErr(mp);
	CDSLRule *prule = CDSLRuleParser::PdslruleParse(
		mp, GPOPT_DSL_NOT_EXISTS_DISTINCT_DROP_RULE, "EQ", &strErr);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftAntiSemiApply ==
				prule->EopidSrcRoot());
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	GPOS_UNITTEST_ASSERT(!pmodel->FDedupDrop());
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	// New bindings preserve the scalar subquery; unnesting is a separate rule.
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT((*pexprTarget)[0] == pexprOuter);
	GPOS_UNITTEST_ASSERT(COperator::EopScalarSubqueryNotExists == (*pexprTarget)[1]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT((*(*pexprTarget)[1])[0] == pexprInnerGet);
	// Feed that exact result into the production lowering rule. No legacy
	// PredicateNotExists extraction or native preprocessing is involved.
	CAutoRef<CDSLRule> lowering(CDSLRuleParser::PdslruleParse(mp,
		"Filter<Not(Exists(t1)) a0 a1>(Input<t0>)|AntiApply(Input<t2>,Input<t3>)|t2 := t0;t3 := t1",
		"EQ", &strErr));
	GPOS_UNITTEST_ASSERT(nullptr != lowering.Value());
	CAutoRef<CDSLModel> next(GPOS_NEW(mp) CDSLModel(mp));
	GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, lowering.Value()).FMatch(
		lowering->PfragSrc()->PopRoot(), pexprTarget, next.Value()));
	GPOS_UNITTEST_ASSERT(checker.FCheck(lowering.Value(), next.Value()));
	CAutoRef<CExpression> applied(CDSLInstantiator(mp).PexprInstantiate(lowering.Value(), next.Value()));
	GPOS_UNITTEST_ASSERT(nullptr != applied.Value());
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalLeftAntiSemiApply == applied->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT((*applied)[0] == pexprOuter && (*applied)[1] == pexprInnerGet);
	GPOS_UNITTEST_ASSERT(CUtils::FScalarConstTrue((*applied)[2]));

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_PostApplyNotExistsDistinctDrop()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CColRefArray *pdrgpcrOuter = nullptr;
	CExpression *pexprOuter =
		fix.PexprLogicalGet("not_exists_apply_outer", 2, &pdrgpcrOuter);
	CColRefArray *pdrgpcrInner = nullptr;
	CExpression *pexprInnerGet =
		fix.PexprLogicalGet("not_exists_apply_inner", 2, &pdrgpcrInner);
	CColRefArray *pdrgpcrGroup = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrGroup->Append((*pdrgpcrInner)[0]);
	CExpression *pexprDistinct =
		fix.PexprLogicalGbAgg(pexprInnerGet, pdrgpcrGroup);
	pdrgpcrGroup->Release();
	CExpression *pexprSource =
		CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApply>(
			mp, pexprOuter, pexprDistinct, (*pdrgpcrInner)[0],
			COperator::EopScalarSubqueryNotExists);

	CWStringDynamic strErr(mp);
	CDSLRule *prule = CDSLRuleParser::PdslruleParse(
		mp, GPOPT_DSL_NOT_EXISTS_DISTINCT_DROP_RULE, "EQ", &strErr);
	GPOS_UNITTEST_ASSERT(nullptr != prule);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);
	GPOS_UNITTEST_ASSERT(matcher.FMatch(prule->PfragSrc()->PopRoot(), pexprSource,
							   pmodel));
	GPOS_UNITTEST_ASSERT(!pmodel->FDedupDrop());
	CDSLConstraintChecker checker(mp);
	GPOS_UNITTEST_ASSERT(checker.FCheck(prule, pmodel));
	CDSLInstantiator instantiator(mp);
	CExpression *pexprTarget =
		instantiator.PexprInstantiate(prule, pmodel);
	GPOS_UNITTEST_ASSERT(nullptr != pexprTarget);
	GPOS_UNITTEST_ASSERT(COperator::EopLogicalSelect == pexprTarget->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT((*pexprTarget)[0] == pexprOuter);
	GPOS_UNITTEST_ASSERT(COperator::EopScalarSubqueryNotExists == (*pexprTarget)[1]->Pop()->Eopid());
	GPOS_UNITTEST_ASSERT((*(*pexprTarget)[1])[0] == pexprInnerGet);

	pexprTarget->Release();
	pmodel->Release();
	prule->Release();
	pexprSource->Release();
	pexprInnerGet->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLExistsTest::EresUnittest_ExistsPolarityIsolation()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CExpression *pexprOuter = fix.PexprLogicalGet("polarity_outer", 1);
	CExpression *pexprInner = fix.PexprLogicalGet("polarity_inner", 1);
	CExpression *pexprScalarExists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), pexprInner);
	CExpression *pexprPositive = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter, pexprScalarExists);

	CWStringDynamic strErr(mp);
	CDSLRule *pruleNotExists = CDSLRuleParser::PdslruleParse(
		mp,
		"NotExists(Input<t0>,Input<t1>)|NotExists(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1)",
		"EQ", &strErr);
	GPOS_UNITTEST_ASSERT(nullptr != pruleNotExists);
	CDSLModel *pmodelPositive = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherNotExists(mp, pruleNotExists);
	GPOS_UNITTEST_ASSERT(!matcherNotExists.FMatch(
		pruleNotExists->PfragSrc()->PopRoot(), pexprPositive, pmodelPositive));

	CExpression *pexprOuter2 = fix.PexprLogicalGet("polarity_outer2", 1);
	CExpression *pexprInner2 = fix.PexprLogicalGet("polarity_inner2", 1);
	CExpression *pexprScalarNotExists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryNotExists(mp), pexprInner2);
	CExpression *pexprNegative = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalSelect(mp), pexprOuter2,
		pexprScalarNotExists);
	CWStringDynamic strErrExists(mp);
	CDSLRule *pruleExists = CDSLRuleParser::PdslruleParse(
		mp,
		"Exists(Input<t0>,Input<t1>)|Exists(Input<t2>,Input<t3>)|"
		"TableEq(t2,t0);TableEq(t3,t1)",
		"EQ", &strErrExists);
	GPOS_UNITTEST_ASSERT(nullptr != pruleExists);
	CDSLModel *pmodelNegative = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcherExists(mp, pruleExists);
	GPOS_UNITTEST_ASSERT(!matcherExists.FMatch(pruleExists->PfragSrc()->PopRoot(),
								   pexprNegative, pmodelNegative));

	pmodelNegative->Release();
	pruleExists->Release();
	pexprNegative->Release();
	pmodelPositive->Release();
	pruleNotExists->Release();
	pexprPositive->Release();
	return GPOS_OK;
}

// EOF
