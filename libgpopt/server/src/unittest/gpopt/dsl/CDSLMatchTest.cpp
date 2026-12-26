//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLMatchTest.cpp
//
//	@doc:
//		Implementation of the generic-matcher tests (see header). Migrates the
//		SKELETON slice of WeTune Match.java: the INPUT opaque-subtree binding, the
//		operator-identity dispatch, and relational-child recursion. Per-operator
//		SYMBOL binding (Filter conjuncts, join keys, Proj/Agg attrs) is asserted by
//		the dedicated components' tests (#25 / #27).
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLMatchTest.h"

#include <cstring>
#include <string>

#include "gpos/base.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarValuesList.h"
#include "gpopt/operators/CScalarSwitchCase.h"
#include "gpopt/operators/CScalarArrayRefIndexList.h"
#include "gpopt/operators/CScalarSortGroupClause.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

// local helper: parse a rule DSL string to IR, returning NULL on failure. The
// matcher tests only care about the SOURCE fragment, so target/constraints just
// need to parse.
static CDSLRule *
PdslruleParseLocal(CMemoryPool *mp, const CHAR *sz_dsl)
{
	CWStringDynamic strErr(mp);
	return CDSLRuleParser::PdslruleParse(mp, sz_dsl, "EQ" /*verdict*/, &strErr);
}

// walk to the first relational child of an op (its child[0] template)
static CDSLOp *
PopFirstChild(CDSLOp *pop)
{
	if (nullptr == pop || 0 == pop->UlChildren())
	{
		return nullptr;
	}
	return (*pop)[0];
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatchTest::EresUnittest
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLMatchTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_InputBindsAnySubtree),
		GPOS_UNITTEST_FUNC(
			CDSLMatchTest::EresUnittest_SelectRootMatchesAndRecurses),
		GPOS_UNITTEST_FUNC(
			CDSLMatchTest::EresUnittest_JoinRootMatchesBothChildren),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_IdentityGateRejects),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_DeepestFailure),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_TypedPredicateResultTypes),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_TypedScalarValueKinds),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_ModelOptionalBindings),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_ContextSkipsUnsafeCandidates),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_ContextNestedGuards),
		GPOS_UNITTEST_FUNC(CDSLMatchTest::EresUnittest_ConjunctionKeyPartition),
	};

	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLMatchTest::EresUnittest_ConjunctionKeyPartition()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (ULONG mode = 0; mode < 11; ++mode)
	{
		const BOOL binary = mode >= 9;
		const std::string text =
			"InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|"
			"InnerJoin<p3 a5 a6>(Input<t2>,Input<t3>)|"
			"t2 := t0;t3 := t1;p3 := p0;a5 := a0;a6 := a1;" +
			std::string(mode == 1 ? "And(p2,p1) := p0;" : "And(p1,p2) := p0;") +
			(mode == 4 ? "OutputAttrs(a3,t0);OutputAttrs(a4,t1);" :
			 "a2 := ScalarDeps(p1);AttrsIntersect(a3,a2,t0);AttrsIntersect(a4,a2,t1);") +
			(mode == 7 ? "Deterministic(p0)" : "CorrelationEquality(p1,a3,a4)") +
			(mode == 8 ? ";ErrorFree(p0)" : "");
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *left_columns = nullptr;
		CColRefArray *right_columns = nullptr;
		CExpression *left = fix.PexprLogicalGet("left", 2, &left_columns);
		CExpression *right = fix.PexprLogicalGet("right", 2, &right_columns);
		CExpression *residual = fix.PexprEqPred((*left_columns)[0], (*left_columns)[1]);
		if (mode == 5 || (mode >= 7 && !binary))
		{
			residual->Release();
			CColRefArray *query_columns = nullptr;
			CExpression *query = fix.PexprLogicalGet("unbounded", 1, &query_columns);
			residual = CUtils::PexprScalarEqCmp(mp,
				GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, (*query_columns)[0], false, false), query),
				CUtils::PexprScalarConstInt4(mp, 0));
		}
		CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
		auto *key = fix.PexprEqPred((*left_columns)[0], (*right_columns)[0]);
		children->Append(mode == 10 ? residual : key);
		children->Append(mode == 10 ? key : residual);
		if (!binary)
		{
			CExpressionArray *tail = GPOS_NEW(mp) CExpressionArray(mp);
			if (mode != 4) tail->Append(fix.PexprEqPred((*right_columns)[1], (*left_columns)[1]));
			tail->Append(fix.PexprEqPred((*left_columns)[0], (*right_columns)[0]));
			if (mode == 6)
				for (ULONG i = 0; i < 64; ++i)
					tail->Append(fix.PexprEqPred((*left_columns)[i % 2], (*right_columns)[i % 2]));
			if (mode == 2)
				children->Append(CUtils::PexprScalarBoolOp(mp, CScalarBoolOp::EboolopAnd, tail));
			else
			{
				for (ULONG i = 0; i < tail->Size(); ++i)
				{ (*tail)[i]->AddRef(); children->Append((*tail)[i]); }
				tail->Release();
			}
		}
		CExpression *predicate = CUtils::PexprScalarBoolOp(mp,
			mode == 3 ? CScalarBoolOp::EboolopOr : CScalarBoolOp::EboolopAnd, children);
		CExpression *join = fix.PexprLogicalInnerJoin(left, right, predicate);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const auto *root = (*rule->PfragSrc()->PopRoot()->Pdrgpsym())[0];
		const auto *definition = rule->Pexprdefs()->Pdef(root);
		const BOOL matched = CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), join, model) &&
			CDSLConstraintChecker(mp).FCheck(rule, model);
		const BOOL reject = mode == 3 || mode == 4 || mode == 7 || mode == 8;
		BOOL valid = matched != reject;
		if (matched)
		{
			const auto *keys = definition->PsymOperand(mode == 1 ? 1 : 0);
			valid = valid && model->PexprPred(root) == predicate &&
				model->PexprPred(definition->PsymOperand(mode == 1 ? 0 : 1)) == residual &&
				(binary ? model->PexprPred(keys) == key
						: model->PexprPred(keys)->Arity() == (mode == 6 ? 67 : 3));
		}
		model->Release(); join->Release(); predicate->Release();
		left->Release(); right->Release(); rule->Release();
		GPOS_UNITTEST_ASSERT(valid);
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLMatchTest::EresUnittest_ModelOptionalBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (EDslSymbolKind kind : {EdslsymAttrs, EdslsymSchema})
	{
		CDSLSymbol *key = GPOS_NEW(mp) CDSLSymbol(mp, kind, "columns", 0, EdslsideSource);
		CDSLModel *columns_model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLModel *copy = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(0 == columns_model->Size() &&
			nullptr == columns_model->PvalLookup(key) &&
			columns_model->FCopyExpressionBindingsTo(copy) && 0 == copy->Size());
		CColRef *first = fix.PcrCreateInt4("first");
		CColRef *second = fix.PcrCreateInt4("second");
		CColRefArray *columns = GPOS_NEW(mp) CColRefArray(mp);
		columns->Append(first);
		columns->Append(second);
		GPOS_UNITTEST_ASSERT(columns_model->FBind(key, columns));
		GPOS_UNITTEST_ASSERT(copy->FCopyExpressionBindingsTo(columns_model) &&
			1 == columns_model->Size() && columns_model->FCopyExpressionBindingsTo(copy) &&
			1 == copy->Size() && columns == copy->PvalLookup(key));
		for (ULONG variant = 0; variant < 4; ++variant)
		{
			CColRefArray *other = GPOS_NEW(mp) CColRefArray(mp);
			other->Append(1 == variant ? second : first);
			if (2 != variant) other->Append(0 == variant ? second : first);
			GPOS_UNITTEST_ASSERT((0 == variant) == columns_model->FBind(key, other));
			GPOS_UNITTEST_ASSERT(columns == columns_model->PvalLookup(key));
			other->Release();
		}
		columns->Release();
		columns_model->Release();
		GPOS_UNITTEST_ASSERT(columns == copy->PvalLookup(key));
		copy->Release();
		key->Release();
	}
	CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
	struct Binding
	{
		EDslSymbolKind kind;
		BOOL (CDSLModel::*set)(const CDSLSymbol *, CExpression *);
		CExpression *(CDSLModel::*get)(const CDSLSymbol *) const;
	} bindings[] = {
		{EdslsymAttrs, &CDSLModel::FSetInSubPred, &CDSLModel::PexprInSubPred},
		{EdslsymAttrs, &CDSLModel::FSetInSubCarrier, &CDSLModel::PexprInSubCarrier},
		{EdslsymPred, &CDSLModel::FSetFilterCarrier, &CDSLModel::PexprFilterCarrier},
		{EdslsymExpr, &CDSLModel::FSetProjectListCarrier, &CDSLModel::PexprProjectListCarrier},
		{EdslsymPred, &CDSLModel::FSetApplyCarrier, &CDSLModel::PexprApplyCarrier},
		{EdslsymSchema, &CDSLModel::FSetProjList, &CDSLModel::PexprProjList},
		{EdslsymSchema, &CDSLModel::FSetProjLimitShell, &CDSLModel::PexprProjLimitShell},
		{EdslsymSchema, &CDSLModel::FSetProjAggShell, &CDSLModel::PexprProjAggShell},
		{EdslsymSchema, &CDSLModel::FSetAggBinding, &CDSLModel::PexprAggBinding},
		{EdslsymWindow, &CDSLModel::FSetWindowCarrier, &CDSLModel::PexprWindowCarrier}};
	CDSLSymbolArray *symbols = GPOS_NEW(mp) CDSLSymbolArray(mp);
	CExpression *value = CUtils::PexprScalarConstBool(mp, true);
	for (const auto &binding : bindings)
	{
		CDSLSymbol *key = GPOS_NEW(mp) CDSLSymbol(mp, binding.kind,
			"key", symbols->Size(), EdslsideSource);
		symbols->Append(key);
		GPOS_UNITTEST_ASSERT(nullptr == (model->*binding.get)(key));
		value->AddRef();
		GPOS_UNITTEST_ASSERT((model->*binding.set)(key, value));
		value->AddRef();
		GPOS_UNITTEST_ASSERT((model->*binding.set)(key, value));
		// A separately constructed equal tree cannot stand in for the window occurrence.
		GPOS_UNITTEST_ASSERT((model->*binding.set)(key,
			CUtils::PexprScalarConstBool(mp, true)) == (binding.kind != EdslsymWindow));
		GPOS_UNITTEST_ASSERT(!(model->*binding.set)(key,
			CUtils::PexprScalarConstBool(mp, false)));
		GPOS_UNITTEST_ASSERT(value == (model->*binding.get)(key));
		for (ULONG i = 0; i + 1 < symbols->Size(); ++i)
			if ((*symbols)[i]->Esymkind() == binding.kind)
				GPOS_UNITTEST_ASSERT(nullptr == (model->*binding.get)((*symbols)[i]));
	}
	CDSLSymbol *left = (*symbols)[0], *right = (*symbols)[1];
	GPOS_UNITTEST_ASSERT(nullptr == model->PexprJoinPred(left, right));
	GPOS_UNITTEST_ASSERT(nullptr == model->PexprJoinPred(left, right, true));
	GPOS_UNITTEST_ASSERT(model->FSetJoinPred(left, right, value));
	GPOS_UNITTEST_ASSERT(value == model->PexprJoinPred(right, left));
	GPOS_UNITTEST_ASSERT(nullptr == model->PexprJoinPred(left, right, true));
	CExpression *different = CUtils::PexprScalarConstBool(mp, false);
	GPOS_UNITTEST_ASSERT(model->FSetJoinPred(left, right, different, true));
	GPOS_UNITTEST_ASSERT(!model->FSetJoinPred(left, right, different));
	CDSLSymbol *fresh = GPOS_NEW(mp) CDSLSymbol(mp, EdslsymAttrs,
		"fresh", symbols->Size(), EdslsideSource);
	symbols->Append(fresh);
	GPOS_UNITTEST_ASSERT(!model->FSetJoinPred(fresh, right, different));
	GPOS_UNITTEST_ASSERT(nullptr == model->PexprJoinPred(fresh, fresh));
	GPOS_UNITTEST_ASSERT(model->FSetJoinPred(fresh, fresh, value));
	GPOS_UNITTEST_ASSERT(value == model->PexprJoinPred(fresh, fresh));
	GPOS_UNITTEST_ASSERT(different == model->PexprJoinPred(right, left, true));
	GPOS_UNITTEST_ASSERT(value == model->PexprJoinPred(left, right));
	CDSLSymbol *schema = (*symbols)[5];
	GPOS_UNITTEST_ASSERT(nullptr == model->PexprVirtualIdentityProj(schema));
	value->AddRef();
	GPOS_UNITTEST_ASSERT(model->FSetVirtualIdentityProj(schema, value));
	GPOS_UNITTEST_ASSERT(value == model->PexprVirtualIdentityProj(schema));
	// Cross the inline storage boundary. Symbol identity is its address,
	// including when two symbols were assigned the same local ID.
	CAutoRef<CDSLModel> copy(GPOS_NEW(mp) CDSLModel(mp));
	constexpr ULONG count = 20;
	for (ULONG i = 0; i < count; ++i)
	{
		auto *pred = GPOS_NEW(mp) CDSLSymbol(mp, EdslsymPred, "p", 0, EdslsideSource);
		symbols->Append(pred);
		GPOS_UNITTEST_ASSERT(model->FBind(pred, value));
		if (i + 1 == count) GPOS_UNITTEST_ASSERT(copy->FBind(pred, different));
	}
	GPOS_UNITTEST_ASSERT(model->Size() == count && !model->FCopyExpressionBindingsTo(copy.Value()));
	GPOS_UNITTEST_ASSERT(copy->Size() == 1);
	CAutoRef<CDSLModel> all(GPOS_NEW(mp) CDSLModel(mp));
	GPOS_UNITTEST_ASSERT(model->FCopyExpressionBindingsTo(all.Value()) && all->Size() == count);
	for (ULONG i = symbols->Size() - count; i < symbols->Size(); ++i)
		GPOS_UNITTEST_ASSERT(all->PexprPred((*symbols)[i]) == value);
	different->Release();
	value->Release();
	model->Release();
	symbols->Release();
	return GPOS_OK;
}

GPOS_RESULT
CDSLMatchTest::EresUnittest_TypedScalarValueKinds()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Filter<ValueBool(n0) a0>(Input<t0>)|Filter<ValueBool(n1) a1>(Input<t1>)|"
		"t1 := t0;n1 := n0;a1 := a0");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	const CDSLSymbol *predicate = (*rule->PfragSrc()->PopRoot()->Pdrgpsym())[0];
	const CDSLSymbol *value = rule->Pexprdefs()->Pdef(predicate)->PsymOperand(0);
	const CDSLSymbol *target = (*rule->PfragTgt()->PopRoot()->Pdrgpsym())[0];
	CDSLMatcher matcher(mp, rule);
	CDSLRule *calls = PdslruleParseLocal(mp,
		"Filter<Compare(c0,v0) a0>(Input<t0>)|Filter<Compare(c1,v1) a1>(Input<t1>)|"
		"t1 := t0;c1 := c0;v1 := v0;a1 := a0");
	GPOS_UNITTEST_ASSERT(nullptr != calls);
	const auto *call_def = calls->Pexprdefs()->Pdef((*calls->PfragSrc()->PopRoot()->Pdrgpsym())[0]);
	CExpression *head = fix.PexprEqConst(fix.PcrCreateInt4("call_arg"), 7);
	CExpression *candidates[] = {
		CUtils::PexprScalarConstBool(mp, true),
		CUtils::PexprScalarConstBool(mp, false, true),
		CUtils::PexprScalarConstInt4(mp, 7),
		CUtils::PexprScalarConstInt8(mp, 7, true),
		fix.PexprLogicalGet("not_a_scalar", 1),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp)),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectElement(mp,
			fix.PcrCreateInt4("not_a_value")), CUtils::PexprScalarConstInt4(mp, 7)),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarValuesList(mp)),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSwitchCase(mp)),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarArrayRefIndexList(mp,
			CScalarArrayRefIndexList::EiltLower)),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSortGroupClause(mp, 1, 0, 0, false, false))};
	GPOS_RESULT result = GPOS_OK;
	for (ULONG kind = 0; kind < GPOS_ARRAY_SIZE(candidates); ++kind)
	{
		CExpression *expression = candidates[kind];
		if (CDSLMatchView::FScalarValue(expression) != (kind < 4) ||
			CDSLMatchView::FBooleanValue(expression) != (kind < 2)) result = GPOS_FAILED;
		CDSLModel *source = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = matcher.FMatchExpression(value, expression, source);
		if (matched != (kind < 4)) result = GPOS_FAILED;
		if (!matched && nullptr != source->PvalLookup(value)) result = GPOS_FAILED;
		source->Release();
		// Bypass source matching: reuse must enforce the same value boundary.
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		model->FBind(value, expression);
		CDSLInstantiator instantiator(mp);
		CExpression *built = instantiator.PexprInstantiateBinding(rule, target, model);
		if ((nullptr != built) != (kind < 2)) result = GPOS_FAILED;
		CRefCount::SafeRelease(built);
		model->Release();
		expression->AddRef();
		CExpression *item = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarProjectElement(mp, fix.PcrCreateInt4("typed_item")), expression);
		if (CDSLExprListUtils::FTypedProjectElement(item) != (2 == kind)) result = GPOS_FAILED;
		item->Release();
		CExpressionArray *arguments = GPOS_NEW(mp) CExpressionArray(mp);
		expression->AddRef();
		arguments->Append(expression);
		arguments->Append(CUtils::PexprScalarConstInt4(mp, 7));
		if (CDSLMatchView::FCallArgumentTypes(head, arguments) != (2 == kind)) result = GPOS_FAILED;
		CDSLModel *call_model = GPOS_NEW(mp) CDSLModel(mp);
		call_model->FBind(call_def->PsymOperand(0), head);
		call_model->FBind(call_def->PsymOperand(1), arguments);
		CDSLInstantiator call_instantiator(mp);
		CExpression *call = call_instantiator.PexprInstantiateBinding(calls,
			(*calls->PfragTgt()->PopRoot()->Pdrgpsym())[0], call_model);
		if ((nullptr != call) != (2 == kind)) result = GPOS_FAILED;
		CRefCount::SafeRelease(call);
		call_model->Release();
		head->Pop()->AddRef();
		CExpression *candidate_call = GPOS_NEW(mp) CExpression(mp, head->Pop(), arguments);
		if (kind >= 4 && (CDSLMatchView::FScalarCall(candidate_call) ||
			CDSLMatchView::FCallArgumentTypes(candidate_call, head->PdrgPexpr()))) result = GPOS_FAILED;
		candidate_call->Release();
		expression->Release();
	}
	head->Release();
	calls->Release();
	rule->Release();
	return result;
}

GPOS_RESULT
CDSLMatchTest::EresUnittest_TypedPredicateResultTypes()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	const CHAR *rules[] = {
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"t1 := t0;p1 := p0;a1 := a0",
		"Filter<p0 a0>(Input<t0>)|Filter<Not(Not(p0)) a1>(Input<t1>)|"
		"t1 := t0;a1 := a0"};
	CDSLRule *nested_rule = PdslruleParseLocal(mp,
		"Filter<Not(Not(p0)) a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"t1 := t0;p1 := p0;a1 := a0");
	GPOS_UNITTEST_ASSERT(nullptr != nested_rule);
	CDSLMatcher nested_matcher(mp, nested_rule);
	GPOS_RESULT result = GPOS_OK;
	for (const CHAR *text : rules)
	{
		CDSLRule *rule = PdslruleParseLocal(mp, text);
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CDSLOp *root = rule->PfragSrc()->PopRoot();
		for (ULONG kind = 0; kind < 5; ++kind)
		{
			const BOOL valid = kind < 3;
			CExpression *predicate = valid
				? CUtils::PexprScalarConstBool(mp, 0 == kind, 2 == kind)
				: CUtils::PexprScalarConstInt8(mp, 7, 4 == kind);
			CExpression *input = fix.PexprLogicalGet("typed_predicate", 1);
			predicate->AddRef();
			CExpression *nested = CUtils::PexprNegate(mp, CUtils::PexprNegate(mp, predicate));
			CDSLModel *nested_model = GPOS_NEW(mp) CDSLModel(mp);
			if (valid != nested_matcher.FMatchPredicate(
				(*nested_rule->PfragSrc()->PopRoot()->Pdrgpsym())[0], nested, nested_model))
				result = GPOS_FAILED;
			nested_model->Release();
			nested->Release();
			CExpression *source = fix.PexprLogicalSelect(input, predicate);
			CDSLModel *matched = GPOS_NEW(mp) CDSLModel(mp);
			CDSLMatcher matcher(mp, rule);
			if (valid != matcher.FMatch(root, source, matched))
				result = GPOS_FAILED;
			matched->Release();
			// Bypass source matching to test reuse and Boolean construction too.
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			CColRefArray *attrs = GPOS_NEW(mp) CColRefArray(mp);
			model->FBind((*(*root)[0]->Pdrgpsym())[0], input);
			model->FBind((*root->Pdrgpsym())[0], predicate);
			model->FBind((*root->Pdrgpsym())[1], attrs);
			CDSLInstantiator instantiator(mp);
			CExpression *target = instantiator.PexprInstantiate(rule, model);
			if (valid != (nullptr != target))
				result = GPOS_FAILED;
			CRefCount::SafeRelease(target);
			attrs->Release();
			model->Release();
			source->Release();
			predicate->Release();
			input->Release();
		}
		rule->Release();
	}
	nested_rule->Release();
	return result;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatchTest::EresUnittest_InputBindsAnySubtree
//
//	@doc:
//		WeTune: Match.matchOne INPUT branch — an Input placeholder binds to ANY
//		logical plan node without fixing its operator kind. Input<t0> matches
//		a Select(Get) tree; t0 must bind to the whole non-leaf subtree rather than
//		being narrowed to the Get leaf.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLMatchTest::EresUnittest_InputBindsAnySubtree()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	// a Filter-rooted rule; we reach into its source for the Input template.
	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CDSLOp *popInput = PopFirstChild(prule->PfragSrc()->PopRoot());

	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 2, &pdrgpcrOut);
	CColRef *rgpcr[1] = {(*pdrgpcrOut)[0]};
	CExpression *pexprPred = fix.PexprConjunctionOfAtoms(rgpcr, 1);
	CExpression *pexprSubtree = fix.PexprLogicalSelect(pexprGet, pexprPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);

	GPOS_RESULT eres = GPOS_OK;
	// A relational placeholder must reject scalar expressions without binding
	// them. Use a fresh model so an existing table binding cannot mask this.
	if (nullptr != popInput &&
		(matcher.FMatch(popInput, pexprPred, pmodel) || 0 != pmodel->Size()))
	{
		eres = GPOS_FAILED;
	}
	if (nullptr == popInput || EdslopInput != popInput->Edslop() ||
		!matcher.FMatch(popInput, pexprSubtree, pmodel) || 1 != pmodel->Size())
	{
		eres = GPOS_FAILED;
	}
	else
	{
		// t0 must be bound to the complete Select(Get) subtree we matched.
		const CDSLSymbol *psymT0 = (*popInput->Pdrgpsym())[0];
		if (pexprSubtree != pmodel->PexprTable(psymT0))
		{
			eres = GPOS_FAILED;
		}
	}

	pmodel->Release();
	pexprPred->Release();
	pexprGet->Release();
	pexprSubtree->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatchTest::EresUnittest_SelectRootMatchesAndRecurses
//
//	@doc:
//		Filter<p0 a0>(Input<t0>) — mapped to EopLogicalSelect — matches a live
//		Select(Get, pred): the identity gate passes, recursion descends into the
//		Select's relational child[0] (the Get) and binds t0 to it. The Select's
//		scalar predicate child[1] is beyond the template's relational arity and is
//		left for the filter matcher (#25).
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLMatchTest::EresUnittest_SelectRootMatchesAndRecurses()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 2, &pdrgpcrOut);
	CColRef *rgpcr[1] = {(*pdrgpcrOut)[0]};
	CExpression *pexprPred = fix.PexprConjunctionOfAtoms(rgpcr, 1);
	CExpression *pexprSelect = fix.PexprLogicalSelect(pexprGet, pexprPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLOp *popRoot = prule->PfragSrc()->PopRoot();

	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(popRoot, pexprSelect, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		// the recursion must have bound t0 to the Get under the Select
		CDSLOp *popInput = PopFirstChild(popRoot);
		const CDSLSymbol *psymT0 = (*popInput->Pdrgpsym())[0];
		if (pexprGet != pmodel->PexprTable(psymT0))
		{
			eres = GPOS_FAILED;
		}
	}

	pmodel->Release();
	pexprPred->Release();
	pexprGet->Release();
	pexprSelect->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatchTest::EresUnittest_JoinRootMatchesBothChildren
//
//	@doc:
//		InnerJoin<a0 a1>(Input<t0>,Input<t1>) matches a live InnerJoin(Get,Get,
//		pred): both relational children recurse and bind, and the two <a> join-key
//		symbols bind (M2 — CDSLJoinMatcher). The predicate is a cross-input
//		equality, as required by the two-slot form; the model binds
//		t0, t1, a0, a1 (4 symbols). WeTune: Match.matchOne join branch.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLMatchTest::EresUnittest_JoinRootMatchesBothChildren()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "InnerJoin<a0 a1>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("t0", 2, &pdrgpcrLeft);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRight = fix.PexprLogicalGet("t1", 2, &pdrgpcrRight);
	CExpression *pexprPred = fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLOp *popRoot = prule->PfragSrc()->PopRoot();

	GPOS_RESULT eres = GPOS_OK;
	if (!matcher.FMatch(popRoot, pexprJoin, pmodel))
	{
		eres = GPOS_FAILED;
	}
	else
	{
		// both Input symbols must be bound to the respective Get subtrees; the
		// model also carries the two join-key <a> bindings (M2), so Size()==4.
		CDSLOp *popIn0 = (*popRoot)[0];
		CDSLOp *popIn1 = (*popRoot)[1];
		const CDSLSymbol *psymT0 = (*popIn0->Pdrgpsym())[0];
		const CDSLSymbol *psymT1 = (*popIn1->Pdrgpsym())[0];
		if (pexprLeft != pmodel->PexprTable(psymT0) ||
			pexprRight != pmodel->PexprTable(psymT1) || 4 != pmodel->Size())
		{
			eres = GPOS_FAILED;
		}
	}

	pmodel->Release();
	pexprPred->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprJoin->Release();
	prule->Release();

	// Pre-bound keys must describe the complete Join, even if its target
	// removes the Join and therefore cannot retain a hidden extra equality.
	for (BOOL typed : {false, true})
	for (ULONG boundWidth : {1UL, 2UL})
	for (BOOL reorder : {false, true})
	{
		CDSLRule *rule = PdslruleParseLocal(mp, typed
			? "InnerJoin<a0 a1>(Input<t0>,Input<t1>)|Input<t2>|t2 := t0"
			: "InnerJoin<a0 a1>(Input<t0>,Input<t1>)|Input<t2>|TableEq(t2,t0)");
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *lc = nullptr, *rc = nullptr;
		CExpression *left = fix.PexprLogicalGet("two_keys_left", 2, &lc);
		CExpression *right = fix.PexprLogicalGet("two_keys_right", 2, &rc);
		CExpression *first = fix.PexprEqPred((*lc)[0], (*rc)[0]);
		CExpression *second = fix.PexprEqPred((*lc)[1], (*rc)[1]);
		CExpression *on = CPredicateUtils::PexprConjunction(mp, first, second);
		CExpression *join = fix.PexprLogicalInnerJoin(left, right, on);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLOp *root = rule->PfragSrc()->PopRoot();
		CColRefArray *bound = GPOS_NEW(mp) CColRefArray(mp);
		for (ULONG i = 0; i < boundWidth; i++)
			bound->Append((*lc)[reorder ? boundWidth - 1 - i : i]);
		GPOS_UNITTEST_ASSERT(model->FBind((*root->Pdrgpsym())[0], bound));
		const BOOL matched = CDSLMatcher(mp, rule).FMatch(root, join, model);
		if (matched != (2 == boundWidth))
		{
			GPOS_TRACE_FORMAT("Join keys: typed=%d boundWidth=%lu reorder=%d matched=%d",
				typed, boundWidth, reorder, matched);
			eres = GPOS_FAILED;
		}
		if (matched && 2 == boundWidth)
		{
			const CColRefArray *aligned = model->PdrgpcrAttrs((*root->Pdrgpsym())[1]);
			GPOS_UNITTEST_ASSERT(nullptr != aligned && 2 == aligned->Size());
			for (ULONG i = 0; i < boundWidth; i++)
				GPOS_UNITTEST_ASSERT((*aligned)[i] == (*rc)[reorder ? boundWidth - 1 - i : i]);
		}
		bound->Release(); model->Release(); join->Release(); on->Release();
		first->Release(); second->Release(); left->Release(); right->Release(); rule->Release();
	}
	return eres;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatchTest::EresUnittest_IdentityGateRejects
//
//	@doc:
//		The operator-identity gate: a Filter-rooted template (EopLogicalSelect)
//		must NOT match a bare Get (EopLogicalGet). WeTune fails immediately when
//		OpKind differs; here FMatch returns false and binds nothing.
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLMatchTest::EresUnittest_IdentityGateRejects()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CExpression *pexprGet = fix.PexprLogicalGet("t0", 2, nullptr);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp);
	CDSLOp *popRoot = prule->PfragSrc()->PopRoot();

	GPOS_RESULT eres = GPOS_OK;
	// Filter template vs bare Get: identity mismatch => no match, no binding
	if (matcher.FMatch(popRoot, pexprGet, pmodel) || 0 != pmodel->Size())
	{
		eres = GPOS_FAILED;
	}

	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLMatchTest::EresUnittest_DeepestFailure()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, "InnerJoin<a0 a1>(Input<t0>,Filter<p0 a2>(Input<t1>))|"
			"Input<t2>|TableEq(t2,t0)");
	if (nullptr == prule)
		return GPOS_FAILED;

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft = fix.PexprLogicalGet("left", 2, &pdrgpcrLeft);
	CExpression *pexprRight = fix.PexprLogicalGet("right", 2, &pdrgpcrRight);
	CExpression *pexprProject =
		fix.PexprLogicalProject(pexprRight, pdrgpcrRight);
	CExpression *pexprPred = fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprProject, pexprPred);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	CDSLMatcher matcher(mp, prule);

	const BOOL fUnexpectedMatch = matcher.FMatch(
		prule->PfragSrc()->PopRoot(), pexprJoin, pmodel);
	const GPOS_RESULT eres = !fUnexpectedMatch && matcher.FHasFailure() &&
		1 == matcher.UlFailureDepth() &&
		EdslopFilter == matcher.EdslopFailureExpected() &&
		0 == std::strcmp("CLogicalProject", matcher.SzFailureActual())
		? GPOS_OK
		: GPOS_FAILED;

	pmodel->Release();
	pexprPred->Release();
	pexprLeft->Release();
	pexprRight->Release();
	pexprProject->Release();
	pexprJoin->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLMatchTest::EresUnittest_ContextSkipsUnsafeCandidates()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (ULONG mode = 0; mode < 5; ++mode)
	{
		const std::string text =
			"Compute<e0 a0 s0>(Input<t0>)|Compute<e1 a1 s1>(Input<t1>)|"
			"Context(n0) := e0;Subquery(a2,t2) := n0;t1 := t0;"
			"e1 := e0;a1 := a0;s1 := s0" + std::string(mode == 0 ? "" :
				(mode == 2 ? ";n1 := n0;ErrorFree(n1)" :
				 (mode == 4 ? ";Deterministic(n0)" : ";ErrorFree(n0)")));
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
		CExpression *queries[2];
		for (ULONG i = 0; i < 2; ++i)
		{
			CColRefArray *columns = nullptr;
			if (i == 0 || mode == 3)
				queries[i] = fix.PexprLogicalGet("unbounded", 1, &columns);
			else
			{
				columns = GPOS_NEW(mp) CColRefArray(mp);
				columns->Append(fix.PcrCreateInt4("empty_value"));
				queries[i] = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, GPOS_NEW(mp) IDatum2dArray(mp)));
			}
			queries[i]->AddRef();
			CExpression *scalar = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubquery(mp, (*columns)[0], false, false), queries[i]);
			items->Append(GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarProjectElement(mp, fix.PcrCreateInt4("result")), scalar));
		}
		CExpression *list = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const auto *root = (*rule->PfragSrc()->PopRoot()->Pdrgpsym())[0];
		const auto *hole = rule->Pexprdefs()->Pdef(root)->PsymOperand(0);
		const auto *input = rule->Pexprdefs()->Pdef(hole)->PsymOperand(1);
		const BOOL matched = CDSLMatcher(mp, rule).FMatchExpression(root, list, model);
		const BOOL valid = mode == 3 ? !matched && nullptr == model->PvalLookup(hole) :
			matched && model->PexprTable(input) == queries[mode == 0 ? 0 : 1];
		model->Release(); list->Release();
		queries[0]->Release(); queries[1]->Release(); rule->Release();
		GPOS_UNITTEST_ASSERT(valid);
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLMatchTest::EresUnittest_ContextNestedGuards()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (ULONG mode = 0; mode < 4; ++mode)
	{
		const std::string text =
			"Filter<p0 a0>(Input<t0>)|Filter<p2 a1>(Input<t1>)|"
			"Context(n0) := p0;BoolValue(p1) := n0;t1 := t0;p2 := p0;a1 := a0;" +
			std::string(mode == 1 ? "p3 := p1;ErrorFree(p3)" : "ErrorFree(p1)") +
			// An already captured ancestor's guard belongs to the full check.
			(mode == 3 ? ";ErrorFree(p0)" : "");
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CColRefArray *columns = nullptr;
		CExpression *query = fix.PexprLogicalGet("unbounded", 1, &columns);
		CExpression *unsafe = CUtils::PexprScalarEqCmp(mp,
			GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubquery(mp, (*columns)[0], false, false), query),
			CUtils::PexprScalarConstInt4(mp, 0));
		CExpression *second = mode == 2 ? unsafe : CUtils::PexprScalarConstBool(mp, true);
		if (mode == 2) second->AddRef();
		CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
		children->Append(unsafe); children->Append(second);
		CExpression *expression = CUtils::PexprScalarBoolOp(mp, CScalarBoolOp::EboolopAnd, children);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const auto *root = (*rule->PfragSrc()->PopRoot()->Pdrgpsym())[0];
		const auto *hole = rule->Pexprdefs()->Pdef(root)->PsymOperand(0);
		const auto *predicate = rule->Pexprdefs()->Pdef(hole)->PsymOperand(0);
		const BOOL matched = CDSLMatcher(mp, rule).FMatchExpression(root, expression, model);
		const BOOL valid = mode == 2
			? !matched && nullptr == model->PvalLookup(hole) && nullptr == model->PvalLookup(predicate)
			: matched && model->PexprPred(predicate) == second;
		model->Release(); expression->Release(); rule->Release();
		GPOS_UNITTEST_ASSERT(valid);
	}
	return GPOS_OK;
}

// EOF
