//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLConstraintTest.cpp
//
//	@doc:
//		Implementation of the constraint-checker tests (see header). Each test
//		parses a rule for its constraint + symbols, builds a Get, manually binds
//		the table/attrs symbols into a model, and asserts FCheck admits/rejects.
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLConstraintTest.h"

#include <string>

#include "gpos/base.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/string/CWStringConst.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"

#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/base/COrderSpec.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CLogicalLeftOuterApply.h"
#include "gpopt/operators/CLogicalLeftOuterCorrelatedApply.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CScalarNullTest.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarArray.h"
#include "gpopt/operators/CScalarArrayCmp.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarSortGroupClause.h"
#include "gpopt/operators/CScalarOp.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarIf.h"
#include "gpopt/operators/CScalarCoalesce.h"
#include "naucrates/base/IDatumInt8.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubqueryNotExists.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

// parse a rule DSL string to IR (verdict EQ); NULL on failure.
static CDSLRule *
PdslruleParseLocal(CMemoryPool *mp, const CHAR *sz_dsl)
{
	CWStringDynamic strErr(mp);
	return CDSLRuleParser::PdslruleParse(mp, sz_dsl, "EQ" /*verdict*/, &strErr);
}

// find the first source-fragment symbol with the given name (e.g. "t0", "a0").
// Returns NULL if absent.
static const CDSLSymbol *
PsymByName(CDSLRule *prule, const CHAR *sz_name)
{
	CDSLSymbolArray *pdrgpsym = prule->PfragSrc()->Pdrgpsym();
	const ULONG ulSyms = pdrgpsym->Size();

	// narrow name length
	ULONG ulNameLen = 0;
	while (0 != sz_name[ulNameLen])
	{
		ulNameLen++;
	}

	for (ULONG ul = 0; ul < ulSyms; ul++)
	{
		const CDSLSymbol *psym = (*pdrgpsym)[ul];
		const CWStringConst *pstr = psym->PstrName();
		if (pstr->Length() != ulNameLen)
		{
			continue;
		}
		const WCHAR *wsz = pstr->GetBuffer();
		BOOL fEq = true;
		for (ULONG i = 0; i < ulNameLen; i++)
		{
			if (wsz[i] != (WCHAR) sz_name[i])
			{
				fEq = false;
				break;
			}
		}
		if (fEq)
		{
			return psym;
		}
	}
	return nullptr;
}

// bind table symbol -> Get subtree, attrs symbol -> the given single column.
static void
BindTableAndAttr(CDSLModel *pmodel, const CDSLSymbol *psymTable,
				 CExpression *pexprGet, const CDSLSymbol *psymAttrs,
				 CColRef *pcr, CMemoryPool *mp)
{
	pmodel->FBind(psymTable, pexprGet);
	CColRefArray *pdrgpcr = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcr->Append(pcr);
	pmodel->FBind(psymAttrs, pdrgpcr);
	pdrgpcr->Release();
}

static GPOS_RESULT
EresColumnPublicationOrder()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Input<t0>|Union<a0 s0>(Input<t1>,Input<t2>)|"
		"t1 := t0;t2 := t0;OutputAttrs(a0,t0);SchemaFromAttrs(s0,a0)");
	GPOS_UNITTEST_ASSERT(rule);
	// Resume before, at and after the transition from inline storage to the map.
	const auto *keys = rule->PfragTgt()->Pdrgpsym();
	CDSLSymbolMap<CColRefArray, 1> columns;
	GPOS_UNITTEST_ASSERT(keys->Size() >= 3);
	for (ULONG i = 0; i < keys->Size(); ++i)
		GPOS_UNITTEST_ASSERT(columns.Insert(mp, (*keys)[i], GPOS_NEW(mp) CColRefArray(mp)));
	for (ULONG first = 0; first <= columns.Size(); ++first)
	{
		ULONG pos = first;
		const BOOL ok = columns.FAll([&](const CDSLSymbol *key, CColRefArray *) {
			return pos < keys->Size() && (*keys)[pos++] == key;
		}, first);
		GPOS_UNITTEST_ASSERT(ok && pos == keys->Size());
	}

	// A different model must still check a conflicting, already cached output.
	auto *input = fix.PexprLogicalGet("publish_columns", 2, nullptr);
	auto *model = GPOS_NEW(mp) CDSLModel(mp);
	auto *trial = GPOS_NEW(mp) CDSLModel(mp);
	const auto *table = PsymByName(rule, "t0");
	GPOS_UNITTEST_ASSERT(model->FBind(table, input) && trial->FBind(table, input));
	CDSLInstantiator binder(mp, *model);
	const auto *output = (*rule->PfragTgt()->PopRoot()->Pdrgpsym())[0];
	auto *empty = GPOS_NEW(mp) CColRefArray(mp);
	GPOS_UNITTEST_ASSERT(trial->FBind(output, empty));
	empty->Release();
	for (ULONG i = 0; i < rule->Pdrgpcon()->Size(); ++i)
	{
		auto *constraint = (*rule->Pdrgpcon())[i];
		if (constraint->Edslcon() != EdslconOutputAttrs) continue;
		const auto bind = [&](CDSLModel *target) {
			return binder.FResolveConstraintInputs(rule, constraint, target) &&
				binder.FPublishConstraintOutputs(constraint, target);
		};
		GPOS_UNITTEST_ASSERT(bind(model) && !bind(trial) && bind(model));
	}
	GPOS_UNITTEST_ASSERT(model->FDerivedBinding(output));
	trial->Release();
	model->Release();
	input->Release();
	rule->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresRepeatedFrameBounds()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	// RowsFrame captures both bounds through the legacy constraint interface.
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Window<a0 o0 m0 w0>(Input<t0>)|Input<t1>|TableEq(t1,t0);RowsFrame(m0,b0,b1)");
	GPOS_UNITTEST_ASSERT(rule);
	for (INT offset : {1, 2})
	{
		auto *model = GPOS_NEW(mp) CDSLModel(mp);
		auto *frames = GPOS_NEW(mp) CWindowFrameArray(mp);
		// Distinct expression objects must agree on both edge and offset.
		for (INT value : {1, offset})
			frames->Append(GPOS_NEW(mp) CWindowFrame(mp, CWindowFrame::EfsRows,
				CWindowFrame::EfbBoundedPreceding, CWindowFrame::EfbCurrentRow,
				CUtils::PexprScalarConstInt8(mp, value), nullptr, CWindowFrame::EfesNone,
				0, 0, 0, true, false));
		GPOS_UNITTEST_ASSERT(model->FBind(PsymByName(rule, "m0"), frames));
		frames->Release();
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model) == (offset == 1));
		model->Release();
	}
	rule->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresScalarSubqueryTotality()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (ULONG rows = 0; rows < 3; ++rows)
	for (ULONG shape = 0; shape < 6; ++shape)
	{
		CColRefArray *columns = nullptr;
		CExpression *carrier = fix.PexprLogicalGet("scalar_bound", 1, &columns);
		columns->AddRef();
		IDatum2dArray *values = GPOS_NEW(mp) IDatum2dArray(mp);
		for (ULONG i = 0; i < rows; ++i)
		{
			CExpression *value = CUtils::PexprScalarConstNull(
				mp, (*columns)[0]->RetrieveType(), default_type_modifier);
			IDatum *datum = CScalarConst::PopConvert(value->Pop())->GetDatum();
			datum->AddRef();
			IDatumArray *row = GPOS_NEW(mp) IDatumArray(mp);
			row->Append(datum);
			values->Append(row);
			value->Release();
		}
		CExpression *query = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, values));
		if (shape == 0 && rows <= 1)
		{
			CExpression *group = fix.PexprLogicalGbAgg(query, columns);
			GPOS_UNITTEST_ASSERT(dslproperties::FAtMostOneDistinctGroup(mp, group));
			group->Release();
		}
		if (shape == 1)
			query = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalMaxOneRow(mp), query);
		if (shape == 2)
			query = CUtils::PexprLimit(mp, query, 0, 1);
		if (shape == 3)
		{
			// An arbitrary comparison is not total/repeatable merely because
			// the enclosing query has a finite cardinality bound.
			CExpression *predicate = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarCmp(mp,
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100402),
					GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("=")), IMDType::EcmptEq),
				CUtils::PexprScalarIdent(mp, (*columns)[0]), CUtils::PexprScalarConstInt4(mp, 1));
			CExpression *filtered = fix.PexprLogicalSelect(query, predicate);
			query->Release(); predicate->Release(); query = filtered;
		}
		const CColRef *selected = shape == 4
			? COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
				(*columns)[0]->RetrieveType(), default_type_modifier) : (*columns)[0];
		if (shape == 0 || shape == 3 || shape == 4)
		{
			query->AddRef();
			CExpression *apply = CUtils::PexprLogicalApply<CLogicalLeftOuterApply>(
				mp, fix.PexprLogicalGet("ordinary_outer", 1), query, selected,
				COperator::EopScalarSubquery);
			GPOS_UNITTEST_ASSERT(dslproperties::FQueryDemandInsensitive(apply) ==
								 (shape == 0 && rows <= 1));
			apply->Release();
		}
		CExpression *scalar = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubquery(mp, selected, shape == 5, false), query);
		const BOOL repeatable = rows <= 1 && shape <= 2;
		// LIMIT 1 bounds scalar cardinality even if the chosen row varies.
		const BOOL errorFree = repeatable || shape == 2;
		GPOS_UNITTEST_ASSERT(dslproperties::FQueryDemandInsensitive(scalar) == repeatable);
		CExpression *predicate = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarNullTest(mp), scalar);
		for (const CHAR *property : {"ErrorFree", "Deterministic"})
		{
			const std::string text = std::string(
				"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|") +
				property + "(p1);p1 := p0;a1 := a0;t1 := t0";
			CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
			GPOS_UNITTEST_ASSERT(nullptr != rule);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			BindTableAndAttr(model, PsymByName(rule, "t0"), carrier,
				PsymByName(rule, "a0"), (*columns)[0], mp);
			GPOS_UNITTEST_ASSERT(model->FBind(PsymByName(rule, "p0"), predicate));
			const BOOL expected = std::string(property) == "ErrorFree" ? errorFree : repeatable;
			GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model) == expected);
			model->Release(); rule->Release();
		}
		if (shape <= 3)
		for (BOOL readsSubplan : {false, true})
		{
			// Extraction must not turn a fallible SubPlan lookup into a safe column.
			CColRefArray *selectedColumns = GPOS_NEW(mp) CColRefArray(mp);
			selectedColumns->Append((*columns)[0]);
			query->AddRef();
			CExpression *apply = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalLeftOuterCorrelatedApply(mp, selectedColumns,
					COperator::EopScalarSubquery),
				fix.PexprLogicalGet("deferred_outer", 1), query,
				CUtils::PexprScalarConstBool(mp, true));
			CExpression *lookup = readsSubplan ? GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarNullTest(mp), CUtils::PexprScalarIdent(mp, selected))
				: CUtils::PexprScalarConstBool(mp, true);
			CExpression *consumer = fix.PexprLogicalSelect(apply, lookup);
			for (const CHAR *property : {"ErrorFree", "Deterministic"})
			for (ULONG reference = 0; reference < 3; ++reference)
			{
				const std::string text = std::string(
					"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|") +
					property + (reference == 2 ? "(a1);" : "(p1);") +
					(reference == 1 ? "p1 := And(p0,p0);" : "p1 := p0;") +
					"a1 := a0;t1 := t0";
				CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
				GPOS_UNITTEST_ASSERT(nullptr != rule);
				CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
				GPOS_UNITTEST_ASSERT(CDSLMatcher(mp).FMatch(rule->PfragSrc()->PopRoot(), consumer, model));
				const BOOL expected = std::string(property) == "ErrorFree" ? errorFree : repeatable;
				GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model) == (!readsSubplan || expected));
				model->Release(); rule->Release();
			}
			consumer->Release(); lookup->Release(); apply->Release();
		}
		// Bind preserves lazy demand using a correlated carrier when the query
		// is fallible or may return multiple rows; property guards stay strict.
		CExpression *outer = fix.PexprLogicalGet("scalar_bind_outer", 1);
		for (ULONG context = 0; context < 9; ++context)
		{
			predicate->AddRef();
			CExpression *owner = predicate;
			if (context == 1 || context == 2)
			{
				IMDId *type = CScalar::PopConvert(predicate->Pop())->MdidType(); type->AddRef();
				owner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarIf(mp, type),
					context == 1 ? CUtils::PexprScalarConstBool(mp, false) : predicate,
					context == 1 ? predicate : CUtils::PexprScalarConstBool(mp, true),
					CUtils::PexprScalarConstBool(mp, false));
			}
			else if (context == 3 || context == 4)
			{
				IMDId *type = CScalar::PopConvert(predicate->Pop())->MdidType(); type->AddRef();
				owner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarCoalesce(mp, type),
					context == 3 ? predicate : CUtils::PexprScalarConstBool(mp, true),
					context == 3 ? CUtils::PexprScalarConstBool(mp, true) : predicate);
			}
			else if (context == 5 || context == 6)
				owner = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp,
					context == 5 ? CScalarBoolOp::EboolopAnd : CScalarBoolOp::EboolopOr),
					CUtils::PexprScalarConstBool(mp, context == 6), predicate);
			else if (context == 7)
				owner = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopNot), predicate);
			const CHAR *text =
				"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Bind<n2 a3>(Input<t1>))|"
				"OutputAttrs(a4,t0);DepsDisjoint(p0,a2);DepsDisjoint(a4,a2);"
				"t1 := t0;Context(n0) := p0;Subquery(a2,t2) := n0;"
				"n2 := n0;a3 := a2;n1 := Column(a2);p1 := Context(p0,n1);a1 := ScalarDeps(p1)";
			CDSLRule *rule = PdslruleParseLocal(mp, text);
			GPOS_UNITTEST_ASSERT(nullptr != rule);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			GPOS_UNITTEST_ASSERT(model->FBind(PsymByName(rule, "t0"), outer));
			if (context == 8)
			{
				CExpressionArray *residual = GPOS_NEW(mp) CExpressionArray(mp);
				residual->Append(CUtils::PexprScalarConstBool(mp, false));
				model->SetResidualConjuncts(residual);
			}
			const BOOL matched = CDSLMatcher(mp, rule).FMatchExpression(
				PsymByName(rule, "p0"), owner, model);
			GPOS_UNITTEST_ASSERT(matched == (shape != 4 && shape != 5));
			if (matched)
			{
				GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model));
				CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
				GPOS_UNITTEST_ASSERT(nullptr != target);
				GPOS_UNITTEST_ASSERT((*target)[0]->Pop()->Eopid() == (repeatable
					? COperator::EopLogicalLeftOuterApply : COperator::EopLogicalLeftOuterCorrelatedApply));
				GPOS_UNITTEST_ASSERT(!(*target)[1]->DeriveHasSubquery());
				target->Release();
			}
			model->Release(); rule->Release();
			owner->Release();
		}
		outer->Release(); predicate->Release(); carrier->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresAggregateTotalityScope()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	for (BOOL bounded : {false, true})
	{
		CExpression *input = bounded
			? GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalConstTableGet(mp,
				GPOS_NEW(mp) CColRefArray(mp), GPOS_NEW(mp) IDatum2dArray(mp)))
			: fix.PexprLogicalGet("count_unbounded", 1);
		CExpression *aggregate = CUtils::PexprCountStar(mp, input);
		for (BOOL function : {false, true})
		for (ULONG reference = 0; reference < 3; ++reference)
		{
			// A finite invocation is safe, but does not make COUNT universally
			// total. These identity templates exercise properties, not rewrites.
			std::string text = function
				? "Agg<a0 a1 f0 s0 p0>(Input<t0>)|Agg<a2 a3 f1 s1 p1>(Input<t1>)|"
				  "t1 := t0;a2 := a0;a3 := a1;f1 := f0;s1 := s0;p1 := p0;"
				: "Input<t0>|Input<t1>|t1 := t0;";
			if (reference == 2) text += function ? "f2 := f1;" : "t2 := t1;";
			text += std::string("ErrorFree(") + (function ? "f" : "t") +
				std::to_string(reference) + ")";
			CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
			if (nullptr == rule) { aggregate->Release(); return GPOS_FAILED; }
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			const BOOL matched = CDSLMatcher(mp, rule).FMatch(
				rule->PfragSrc()->PopRoot(), aggregate, model);
			const BOOL accepted = matched && CDSLConstraintChecker(mp).FCheck(rule, model);
			ok &= matched && accepted == (bounded && !function);
			if (!matched || accepted != (bounded && !function))
				GPOS_TRACE_FORMAT("aggregate totality bounded=%d function=%d matched=%d accepted=%d",
					bounded, function, matched, accepted);
			model->Release(); rule->Release();
		}
		// Output safety belongs to the actual group, even through a target alias.
		CDSLRule *output = PdslruleParseLocal(mp,
			"Agg<a0 a1 a2 f0 s0 p0>(Input<t0>)|Agg<a3 a4 a5 f1 s1 p1>(Input<t1>)|"
			"t1 := t0;a3 := a0;a4 := a1;a5 := a2;f1 := f0;s1 := s0;p1 := p0;ErrorFree(a5)");
		CDSLModel *boundModel = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(output && CDSLMatcher(mp, output).FMatch(
			output->PfragSrc()->PopRoot(), aggregate, boundModel));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(output, boundModel) == bounded);
		boundModel->Release();
		output->Release();
		for (const CHAR *reference : {"t0", "t1", "t2"})
		{
			const std::string text = std::string(
				"Input<t0>|Input<t1>|t1 := t0;t2 := t1;Deterministic(") + reference + ")";
			CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
			GPOS_UNITTEST_ASSERT(nullptr != rule);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatch(
				rule->PfragSrc()->PopRoot(), aggregate, model));
			// Query repeatability reuses the conservative total/repeatable tree
			// domain, not a new assumption about an opaque table placeholder.
			ok &= CDSLConstraintChecker(mp).FCheck(rule, model) == bounded;
			model->Release(); rule->Release();
		}
		aggregate->Release();
	}
	// A bound above the scan cannot travel to a target that drops the LIMIT.
	for (BOOL keep : {false, true})
	{
		CExpression *source = CUtils::PexprCountStar(mp,
			CUtils::PexprLimit(mp, fix.PexprLogicalGet("count_input", 1), 0, 1));
		const std::string text = std::string(
			"Agg<a0 a1 a2 f0 s0 p0>(Limit<n0 n1>(Input<t0>))|Agg<a3 a4 a5 f1 s1 p1>(") +
			(keep ? "Limit<n2 n3>(Input<t1>)" : "Input<t1>") +
			")|t1 := t0;a3 := a0;a4 := a1;a5 := a2;f1 := f0;s1 := s0;p1 := p0;ErrorFree(a2)" +
			(keep ? ";n2 := n0;n3 := n1" : "");
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(rule && CDSLMatcher(mp, rule).FMatch(
			rule->PfragSrc()->PopRoot(), source, model));
		GPOS_UNITTEST_ASSERT(CDSLConstraintChecker(mp).FCheck(rule, model));
		CExpression *target = CDSLInstantiator(mp).PexprInstantiate(rule, model);
		GPOS_UNITTEST_ASSERT((nullptr != target) == keep);
		CRefCount::SafeRelease(target);
		model->Release(); rule->Release(); source->Release();
	}
	for (BOOL bounded : {false, true})
	for (BOOL validComparison : {false, true})
	{
		CColRefArray *columns = nullptr;
		CExpression *input = fix.PexprLogicalGet("count_distinct", 1, &columns);
		if (bounded)
		{
			columns->AddRef();
			input->Release();
			IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
			for (ULONG i = 0; i < 3; ++i)
			{
				CExpression *value = i == 2
					? CUtils::PexprScalarConstNull(mp, (*columns)[0]->RetrieveType(), default_type_modifier)
					: CUtils::PexprScalarConstInt4(mp, 1);
				IDatum *datum = CScalarConst::PopConvert(value->Pop())->GetDatum();
				datum->AddRef();
				IDatumArray *row = GPOS_NEW(mp) IDatumArray(mp);
				row->Append(datum);
				rows->Append(row);
				value->Release();
			}
			input = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, rows));
		}
		CExpression *count = CUtils::PexprCount(mp, (*columns)[0], true, false);
		(*count)[EaggfuncIndexDistinct]->PdrgPexpr()->Append(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSortGroupClause(mp, 0, validComparison ? 96 : 97, 97, false, true)));
		CColRef *output = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
			COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(
				CScalarAggFunc::PopConvert(count->Pop())->MdidType()), default_type_modifier);
		CExpression *list = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp),
			CUtils::PexprScalarProjectElement(mp, output, count));
		CExpression *aggregate = CUtils::PexprLogicalGbAggGlobal(mp,
			GPOS_NEW(mp) CColRefArray(mp), input, list);
		GPOS_UNITTEST_ASSERT(dslproperties::FQueryDemandInsensitive(aggregate) ==
			validComparison);
		// The int4 value domain also bounds an invocation without its input tree.
		GPOS_UNITTEST_ASSERT(dslproperties::FQueryDemandInsensitive(count) == validComparison);
		aggregate->Release();
	}
	// A bigint DISTINCT argument can exceed the counter unless the input itself is bounded.
	CColRef *wide = COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
		COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(&CMDIdGPDB::m_mdid_int8), default_type_modifier);
	CExpression *wideCount = CUtils::PexprCount(mp, wide, true, false);
	(*wideCount)[EaggfuncIndexDistinct]->PdrgPexpr()->Append(GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSortGroupClause(mp, 0, 410, 412, false, true)));
	GPOS_UNITTEST_ASSERT(!dslproperties::FScalarTreeProvablyErrorFree(wideCount));
	GPOS_UNITTEST_ASSERT(dslproperties::FScalarTreeProvablyErrorFree(wideCount, CMaxCard(2)));
	wideCount->Release();
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresScalarContextHeads()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	auto *rule = PdslruleParseLocal(mp,
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Bind<n2 a3>(Input<t1>))|"
		"t1 := t0;Context(n0) := p0;BoolValue(p2) := n0;Not(p3) := p2;"
		"Exists(t2) := p3;n2 := n0;n1 := Column(a3);p1 := Context(p0,n1);a1 := ScalarDeps(p1)");
	GPOS_UNITTEST_ASSERT(rule);
	const auto *symbol = PsymByName(rule, "p0");
	for (BOOL compact : {false, true})
	{
		auto *first = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp),
			fix.PexprLogicalGet("first", 1));
		auto *inner = fix.PexprLogicalGet("second", 1);
		auto *second = compact
			? GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryNotExists(mp), inner)
			: GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopNot),
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), inner));
		auto *root = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopOr),
			first, second);
		auto *model = GPOS_NEW(mp) CDSLModel(mp);
		GPOS_UNITTEST_ASSERT(CDSLMatcher(mp, rule).FMatchExpression(symbol, root, model));
		GPOS_UNITTEST_ASSERT(model->PexprTable(PsymByName(rule, "t2")) == inner);
		GPOS_UNITTEST_ASSERT(model->PcontextScalar(symbol)->Path() == std::vector<ULONG>{1});
		model->Release();
		root->Release();
	}
	rule->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresExistentialProjectionDemand()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	for (ULONG shape = 0; shape < 7; ++shape)
	for (BOOL negated : {false, true})
	{
		CColRefArray *cols = nullptr;
		CExpression *input = fix.PexprLogicalGet("existence_projection", 1, &cols);
		input->AddRef();
		CExpression *value = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubquery(mp, (*cols)[0], false, false), input);
		GPOS_UNITTEST_ASSERT(!dslproperties::FScalarTreeProvablyErrorFree(value));
		if (3 == shape)
		{
			value->Release();
			value = fix.PexprGenerateSeries((*cols)[0]);
		}
		if (1 == shape) input = CUtils::PexprLimit(mp, input, 1, 1);
		CExpression *query = CUtils::PexprAddProjection(mp, input, value);
		CColRef *result = CScalarProjectElement::PopConvert((*(*query)[1])[0]->Pop())->Pcr();
		if (4 == shape || 6 == shape)
		{
			query = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalLimit(mp, GPOS_NEW(mp) COrderSpec(mp), true, true, false),
				query, CUtils::PexprScalarConstInt8(mp, 4 == shape ? -1 : 1),
				CUtils::PexprScalarConstInt8(mp, 1));
			query = CUtils::PexprAddProjection(mp, query, CUtils::PexprScalarConstInt4(mp, 0));
		}
		if (2 == shape)
		{
			CExpression *predicate = fix.PexprPredAtom(result);
			CExpression *filtered = fix.PexprLogicalSelect(query, predicate);
			predicate->Release();
			query->Release();
			query = filtered;
		}
		COperator *op = 5 == shape
			? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubquery(mp, result, false, false))
			: (negated ? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
				: GPOS_NEW(mp) CScalarSubqueryExists(mp));
		CExpression *observation = GPOS_NEW(mp) CExpression(mp, op, query);
		const BOOL safe = shape < 2;
		GPOS_UNITTEST_ASSERT(dslproperties::FScalarTreeProvablyErrorFree(observation) == safe);
		GPOS_UNITTEST_ASSERT(dslproperties::FScalarTreeProvablyDeterministic(observation) == safe);
		observation->Release();
	}
	return GPOS_OK;
}

static GPOS_RESULT
EresArrayComparisonTotality()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("array_totality", 1, &columns);
	for (ULONG shape = 0; shape < 5; ++shape)
	for (auto quantifier : {CScalarArrayCmp::EarrcmpAny, CScalarArrayCmp::EarrcmpAll})
	{
		CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
		if (4 != shape)
		{
			CExpression *element = CUtils::PexprScalarConstInt4(mp, 1);
			if (3 == shape)
			{
				element->Release();
				input->AddRef();
				element = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, (*columns)[0], false, false), input);
			}
			items->Append(element);
		}
		CExpression *array = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarArray(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 23),
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 1007), 2 == shape), items);
		CExpression *predicate = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarArrayCmp(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 1 == shape ? 100400 : 96),
				GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("=")), quantifier),
			CUtils::PexprScalarIdent(mp, (*columns)[0]), array);
		GPOS_UNITTEST_ASSERT(dslproperties::FScalarTreeProvablyErrorFree(predicate) ==
			(0 == shape || 4 == shape));
		predicate->Release();
	}
	input->Release();
	return GPOS_OK;
}

static GPOS_RESULT
EresDeterministicOperatorHeads()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *cols = nullptr;
	CExpression *input = fix.PexprLogicalGet("operator_stability", 1, &cols);
	BOOL ok = true;
	for (ULONG stability = 0; stability < IMDFunction::EfsSentinel; ++stability)
	for (BOOL comparison : {false, true})
	for (BOOL wrapped : {false, true})
	{
		IMDId *id = GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100400 + stability);
		auto *name = GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("="));
		COperator *op = comparison ?
			static_cast<COperator *>(GPOS_NEW(mp) CScalarCmp(mp, id, name, IMDType::EcmptEq)) :
			static_cast<COperator *>(GPOS_NEW(mp) CScalarOp(mp, id, nullptr, name));
		CExpression *predicate = GPOS_NEW(mp) CExpression(mp, op,
			CUtils::PexprScalarIdent(mp, (*cols)[0]), CUtils::PexprScalarConstInt4(mp, 7));
		const BOOL call = CDSLMatchView::FScalarCall(predicate);
		if (call != (0 == stability))
			GPOS_TRACE_FORMAT("operator call stability=%lu comparison=%d accepted=%d", stability, comparison, call);
		ok &= call == (0 == stability);
		if (wrapped)
			predicate = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopNot), predicate);
		for (const CHAR *text : {
			"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
			"Deterministic(p0);p1 := Not(p0);t1 := t0;a1 := a0",
			"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
			"Deterministic(p1);PredicateNot(p1,p0);TableEq(t1,t0);AttrsEq(a1,a0)"})
		{
			// Property-only fixture: no equivalence of this tree rewrite is asserted.
			// Source and target annotations must inspect the same operator
			// metadata, not infer safety from a binding declaration.
			CDSLRule *rule = PdslruleParseLocal(mp, text);
			if (nullptr == rule) { predicate->Release(); input->Release(); return GPOS_FAILED; }
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			BindTableAndAttr(model, PsymByName(rule, "t0"), input,
				PsymByName(rule, "a0"), (*cols)[0], mp);
			model->FBind(PsymByName(rule, "p0"), predicate);
			const BOOL accepted = CDSLConstraintChecker(mp).FCheck(rule, model);
			if (accepted != (0 == stability))
				GPOS_TRACE_FORMAT("operator stability=%lu comparison=%d wrapped=%d accepted=%d rule=%s",
					stability, comparison, wrapped, accepted, text);
			ok &= accepted == (0 == stability);
			model->Release(); rule->Release();
		}
		// Constructed scalar/list properties inspect their actual tree too.
		for (const CHAR *symbol : {"n0", "e0"})
		for (BOOL deterministic : {false, true})
		{
			const std::string text = std::string(
				"Filter<p0 a0>(Input<t0>)|Compute<e0 a1 s0>(Input<t1>)|"
				"t1 := t0;a1 := a0;SchemaFromAttrs(s0,a0);n1 := Column(a0);n0 := Case(p0,n1,n1);"
				"e1 := Item();e0 := Item(n0,a0,e1);") +
				(deterministic ? "Deterministic(" : "ErrorFree(") + symbol + ")";
			CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
			GPOS_UNITTEST_ASSERT(nullptr != rule);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			BindTableAndAttr(model, PsymByName(rule, "t0"), input,
				PsymByName(rule, "a0"), (*cols)[0], mp);
			model->FBind(PsymByName(rule, "p0"), predicate);
			const BOOL accepted = CDSLConstraintChecker(mp).FCheck(rule, model);
			ok &= accepted == (deterministic && 0 == stability);
			if (accepted != (deterministic && 0 == stability))
				GPOS_TRACE_FORMAT("constructed safety stability=%lu symbol=%s deterministic=%d accepted=%d",
					stability, symbol, deterministic, accepted);
			model->Release(); rule->Release();
		}
		// An attrs alias must retain its source projection's scalar program,
		// even if another metadata check has already materialized the vector.
		for (BOOL materialized : {false, true})
		for (BOOL deterministic : {false, true})
		for (BOOL first : {false, true})
		for (const CHAR *bindings : {
			"t1 := t0;a1 := a2;a2 := a0;s1 := s0",
			"TableEq(t1,t0);AttrsEq(a1,a0);SchemaEq(s1,s0)",
			"t1 := t0;AttrsEq(a1,a0);s1 := s0"})
		{
			const std::string property = deterministic ? "Deterministic(a1)" : "ErrorFree(a1)";
			const std::string text = std::string(
				"Proj<a0 s0>(Input<t0>)|Proj<a1 s1>(Input<t1>)|") +
				(first ? property + ";" + bindings : bindings + (";" + property));
			CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
			input->AddRef();
			predicate->AddRef();
			CExpression *project = CUtils::PexprAddProjection(mp, input, predicate);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			const BOOL matched = nullptr != rule && CDSLMatcher(mp, rule).FMatch(
				rule->PfragSrc()->PopRoot(), project, model);
			if (matched && materialized)
				model->FBindDerived((*rule->PfragTgt()->PopRoot()->Pdrgpsym())[0],
					model->PvalLookup(PsymByName(rule, "a0")));
			const BOOL accepted = matched && CDSLConstraintChecker(mp).FCheck(rule, model);
			// Unknown operator error behavior is rejected even when immutable.
			const BOOL expected = deterministic && 0 == stability;
			ok &= matched && accepted == expected;
			if (!matched || accepted != expected)
				GPOS_TRACE_FORMAT("attrs safety stability=%lu materialized=%d matched=%d accepted=%d rule=%s",
					stability, materialized, matched, accepted, text.c_str());
			model->Release();
			CRefCount::SafeRelease(rule);
			project->Release();
		}
		predicate->Release();
	}
	input->Release();
	return ok ? GPOS_OK : GPOS_FAILED;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintTest::EresUnittest
//---------------------------------------------------------------------------
static GPOS_RESULT
EresMetadataAliasPremises()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("metadata_alias", 1, &columns);
	BOOL ok = true;
	const struct
	{
		std::string aliases;
		std::string guard;
	} cases[] = {
		{"TableEq(t1,t0);PredicateEq(p1,p0);AttrsEq(a1,a0)", "AttrsEmpty(a1)"},
		{"t1 := t0;p1 := p0;AttrsEq(a1,a0)", "AttrsEmpty(a1)"},
		{"t1 := t2;t2 := t0;p1 := p0;a1 := a2;a2 := a0", "AttrsEmpty(a0)"}};
	for (const auto &c : cases)
	for (BOOL empty : {false, true})
	for (BOOL first : {false, true})
	{
		const std::string text = "Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|" +
			(first ? c.guard + ";" + c.aliases : c.aliases + ";" + c.guard);
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		GPOS_UNITTEST_ASSERT(rule != nullptr);
		const auto *attrs = (*rule->PfragTgt()->PopRoot()->Pdrgpsym())[1];
		ok &= rule->PsymBindingOrigin(attrs) == PsymByName(rule, "a0");
		CExpression *predicate = empty ? CUtils::PexprScalarConstBool(mp, true)
			: fix.PexprEqConst((*columns)[0], 1);
		CExpression *source = fix.PexprLogicalSelect(input, predicate);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model);
		const BOOL accepted = matched && CDSLConstraintChecker(mp).FCheck(rule, model);
		ok &= matched && accepted == empty;
		model->Release(); source->Release(); predicate->Release();
		CRefCount::SafeRelease(rule);
	}
	input->Release();
	return ok ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresDependencyBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("dependency_input", 2, &columns);
	for (ULONG i = 0; i < columns->Size(); ++i) (*columns)[i]->MarkAsUsed();
	CExpression *predicate = fix.PexprEqConst((*columns)[0], 1);
	CExpression *source = fix.PexprLogicalSelect(input, predicate);
	BOOL valid = true;
	for (BOOL checkFirst : {false, true})
	for (BOOL alias : {false, true})
	for (BOOL constant : {false, true})
	{
		const std::string check = alias ? "DepsDisjoint(a3,a4)" : "DepsDisjoint(a2,a4)";
		const std::string metadata = "OutputAttrs(a4,t0)";
		const std::string text =
			"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
			"Compare(c0,v0) := p0;Args(n0,v1) := v0;Args(n1,v2) := v1;Args() := v2;"
			"t1 := t0;a1 := a0;p1 := p0;a2 := ScalarDeps(" + std::string(constant ? "n1" : "n0") +
			");a3 := a2;" + (checkFirst ? check + ";" + metadata : metadata + ";" + check);
		CWStringDynamic parseError(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &parseError);
		if (nullptr == rule) GPOS_TRACE(parseError.GetBuffer());
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = nullptr != rule &&
			CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model);
		CDSLConstraintChecker checker(mp);
		const BOOL accepted = matched && checker.FCheck(rule, model);
		if (!matched || accepted != constant)
			GPOS_TRACE_FORMAT("dependency checkFirst=%d alias=%d constant=%d matched=%d accepted=%d",
				checkFirst, alias, constant, matched, accepted);
		valid &= matched && accepted == constant;
		if (accepted) valid &= checker.FCheck(rule, model);
		model->Release();
		CRefCount::SafeRelease(rule);
	}
	// A property consumes metadata; it must never invent an unbound column set.
	CDSLRule *unbound = PdslruleParseLocal(mp,
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"t1 := t0;a1 := a0;p1 := p0;DepsDisjoint(a2,a0)");
	valid &= nullptr == unbound;
	CRefCount::SafeRelease(unbound);
	// Query dependencies are outer references, not the query's output columns.
	CExpression *right = fix.PexprLogicalGet("dependency_right", 1);
	for (BOOL correlated : {false, true})
	{
		CDSLRule *rule = PdslruleParseLocal(mp,
			"Filter<p0 a0 a1>(Input<t0>)|Filter<p1 a2 a3>(Input<t1>)|"
			"t1 := t0;p1 := p0;a2 := a0;a3 := a1;DepsDisjoint(t0,a1)");
		if (!correlated) right->AddRef();
		CExpression *rhs = correlated ? fix.PexprLogicalSelect(right, predicate) : right;
		CExpression *tree = fix.PexprLogicalSelect(rhs, predicate);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		valid &= nullptr != rule && !CDSLConstraintChecker(mp).FCheck(rule, model);
		const BOOL matched = nullptr != rule &&
			CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), tree, model);
		const BOOL accepted = matched && CDSLConstraintChecker(mp).FCheck(rule, model);
		if (!matched || accepted == correlated)
			GPOS_TRACE_FORMAT("query dependencies correlated=%d parsed=%d matched=%d accepted=%d",
				correlated, nullptr != rule, matched, accepted);
		valid &= matched && accepted == !correlated;
		model->Release(); tree->Release(); rhs->Release();
		CRefCount::SafeRelease(rule);
	}
	right->Release();
	source->Release();
	predicate->Release();
	input->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresSubsetBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("subset_input", 2, &columns);
	for (ULONG i = 0; i < columns->Size(); i++)
		(*columns)[i]->MarkAsUsed();
	CExpression *predicate = fix.PexprPredAtom((*columns)[0]);
	CExpression *source = fix.PexprLogicalSelect(input, predicate);
	BOOL valid = true;
	for (BOOL checkFirst : {false, true})
	for (BOOL alias : {false, true})
	for (BOOL empty : {false, true})
	for (const CHAR *domain : {"a2", "s1", "t1"})
	{
		if (empty && domain[0] == 't') continue;
		const std::string check = "AttrsSub(" + std::string(alias ? "a1," : "a0,") + domain + ")";
		const std::string metadata = (empty ? "AttrsEmpty(a2)" : "OutputAttrs(a2,t0)") +
			std::string(";SchemaFromAttrs(s1,a2)");
		const std::string text =
			"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
			"t1 := t0;a1 := a0;p1 := p0;" +
			(checkFirst ? check + ";" + metadata : metadata + ";" + check);
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = nullptr != rule &&
			CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), source, model);
		const BOOL accepted = matched && CDSLConstraintChecker(mp).FCheck(rule, model);
		valid &= matched && accepted == !empty;
		model->Release();
		CRefCount::SafeRelease(rule);
	}
	source->Release();
	predicate->Release();
	input->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresDerivedAttrsNonEmpty()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CExpression *input = fix.PexprLogicalGet("nonempty_input", 2);
	BOOL valid = true;
	for (BOOL checkFirst : {false, true})
	for (BOOL empty : {false, true})
	for (BOOL bound : {false, true})
	{
		const std::string metadata = empty ? "AttrsEmpty(a2)" : "OutputAttrs(a2,t0)";
		const std::string check = "AttrsNonEmpty(a3)";
		const std::string text = "Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
			"t1 := t0;p1 := p0;a1 := a0;a3 := a2;" +
			(checkFirst ? check + ";" + metadata : metadata + ";" + check);
		CWStringDynamic error(mp);
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, text.c_str(), "EQ", &error);
		if (nullptr == rule) GPOS_TRACE_FORMAT("Nonempty fixture rejected: %s (%ls)", text.c_str(), error.GetBuffer());
		GPOS_UNITTEST_ASSERT(nullptr != rule);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		if (bound) model->FBind(PsymByName(rule, "t0"), input);
		const BOOL accepted = CDSLConstraintChecker(mp).FCheck(rule, model);
		valid &= accepted == (bound && !empty);
		model->Release();
		rule->Release();
	}
	input->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

static GPOS_RESULT
EresUniqueOnCardinalityBound()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Proj*<a0 s0>(Input<t0>)|Input<t1>|t1 := t0;Unique(t0,a0)");
	GPOS_UNITTEST_ASSERT(nullptr != rule);
	BOOL ok = true;
	for (ULONG bound = 0; bound < 4; ++bound)
	{
		CColRefArray *columns = nullptr;
		CExpression *schema = fix.PexprLogicalGet("bounded_unique", 2, &columns);
		columns->AddRef();
		schema->Release();
		IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
		for (ULONG row = 0; row < bound; ++row)
		{
			IDatumArray *values = GPOS_NEW(mp) IDatumArray(mp);
			for (ULONG column = 0; column < columns->Size(); ++column)
			{
				CExpression *value = CUtils::PexprScalarConstNull(
					mp, (*columns)[column]->RetrieveType(), default_type_modifier);
				IDatum *datum = CScalarConst::PopConvert(value->Pop())->GetDatum();
				datum->AddRef(); values->Append(datum); value->Release();
			}
			rows->Append(values);
		}
		CExpression *input = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, rows));
		for (ULONG vector = 0; vector < 3; ++vector)
		{
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			model->FBind(PsymByName(rule, "t0"), input);
			CColRefArray *attrs = GPOS_NEW(mp) CColRefArray(mp);
			if (vector == 1) attrs->Append((*columns)[0]);
			if (vector == 2)
				attrs->Append(COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
					(*columns)[0]->RetrieveType(), default_type_modifier));
			model->FBind(PsymByName(rule, "a0"), attrs); attrs->Release();
			const BOOL accepted = CDSLConstraintChecker(mp).FCheck(rule, model);
			ok &= accepted == (bound <= 1 && vector != 2);
			model->Release();
		}
		input->Release();
	}
	rule->Release();
	return ok ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest()
{
	CUnittest rgut[] = {
		GPOS_UNITTEST_FUNC(EresAggregateTotalityScope),
		GPOS_UNITTEST_FUNC(EresScalarSubqueryTotality),
		GPOS_UNITTEST_FUNC(EresColumnPublicationOrder),
		GPOS_UNITTEST_FUNC(EresRepeatedFrameBounds),
		GPOS_UNITTEST_FUNC(EresDeterministicOperatorHeads),
		GPOS_UNITTEST_FUNC(EresArrayComparisonTotality),
		GPOS_UNITTEST_FUNC(EresScalarContextHeads),
		GPOS_UNITTEST_FUNC(EresExistentialProjectionDemand),
		GPOS_UNITTEST_FUNC(EresMetadataAliasPremises),
		GPOS_UNITTEST_FUNC(EresSubsetBindings),
		GPOS_UNITTEST_FUNC(EresDerivedAttrsNonEmpty),
		GPOS_UNITTEST_FUNC(EresDependencyBindings),
		GPOS_UNITTEST_FUNC(EresUniqueOnCardinalityBound),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_ExactBindingEquality),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_SliceCompose),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_DeterministicSubqueryBoundary),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_AttrsSubAdmit),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_AttrsSubReject),
		GPOS_UNITTEST_FUNC(
			CDSLConstraintTest::EresUnittest_AttrsSubAttrsAdmit),
		GPOS_UNITTEST_FUNC(
			CDSLConstraintTest::EresUnittest_AttrsSubAttrsReject),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_UniqueAdmit),
		GPOS_UNITTEST_FUNC(
			CDSLConstraintTest::EresUnittest_UniqueAdmitOnFixedKey),
		GPOS_UNITTEST_FUNC(
			CDSLConstraintTest::EresUnittest_UniqueAdmitThroughJoin),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_UniqueReject),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_OutputAttrsAdmit),
		GPOS_UNITTEST_FUNC(
			CDSLConstraintTest::EresUnittest_OutputAttrsAdmitWithoutKey),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_NotNullAdmit),
		GPOS_UNITTEST_FUNC(
			CDSLConstraintTest::EresUnittest_NotNullThroughLeftJoin),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_NotNullReject),
		GPOS_UNITTEST_FUNC(CDSLConstraintTest::EresUnittest_NullRejectingBindings),
	};

	return CUnittest::EresExecute(rgut, GPOS_ARRAY_SIZE(rgut));
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_ExactBindingEquality()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	BOOL ok = true;
	CTableDescriptor *table = fix.PtabdescCreate("capture_identity", 2);
	CColRefArray *left_columns = nullptr, *right_columns = nullptr;
	CExpression *left = fix.PexprLogicalGet(table, "left", &left_columns);
	table->AddRef();
	CExpression *right = fix.PexprLogicalGet(table, "right", &right_columns);
	// Usage pruning is not a change of base relation or declared column identity.
	(*right_columns)[1]->MarkAsUnused();
	CColRefArray *compared_columns = GPOS_NEW(mp) CColRefArray(mp);
	compared_columns->Append((*left_columns)[0]);
	CExpression *one = fix.PexprEqConst((*left_columns)[0], 1);
	CExpression *two = fix.PexprEqConst((*left_columns)[0], 2);
	CExpression *first_filter = fix.PexprLogicalSelect(left, one);
	CExpression *same_filter = fix.PexprLogicalSelect(left, one);
	CExpression *different_filter = fix.PexprLogicalSelect(left, two);
	CExpression *right_one = fix.PexprEqConst((*right_columns)[0], 1);
	CExpression *right_two = fix.PexprEqConst((*right_columns)[0], 2);
	CExpression *alias_filter = fix.PexprLogicalSelect(right, right_one);
	CExpression *different_alias_filter = fix.PexprLogicalSelect(right, right_two);
	CExpression *correlated_filter = fix.PexprLogicalSelect(right, one);
	CExpression *relations[] = {first_filter, same_filter, different_filter,
		alias_filter, different_alias_filter, left, correlated_filter};
	for (BOOL exact : {false, true})
	{
		for (const CHAR *equality : {"Eq(t0,t1)", "Eq(a0,a1)", "Eq(s0,s1)"})
		{
			const BOOL relation = 't' == equality[3];
			const BOOL schema = 's' == equality[3];
			// These rules isolate premise checking, not certified rewrites.
			CDSLRule *rule = PdslruleParseLocal(mp, (std::string(
				"InnerJoin<p0 a0 a1>(Proj<a2 s0>(Input<t0>),Proj<a3 s1>(Input<t1>))|Input<t2>|") +
				(exact ? "t2 := t0;" : "TableEq(t2,t0);") + equality).c_str());
			if (nullptr == rule) return GPOS_FAILED;
			for (ULONG shape = 0; shape < (relation ? GPOS_ARRAY_SIZE(relations) : 3); ++shape)
			{
				CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
				model->FBind(PsymByName(rule, "t0"), relation ? first_filter : left);
				model->FBind(PsymByName(rule, "t1"), relation
					? relations[shape]
					: (2 == shape ? right : left));
				if (!relation)
				{
					CColRefArray *other = GPOS_NEW(mp) CColRefArray(mp);
					other->Append(2 == shape ? (*right_columns)[0] : (*left_columns)[0]);
					model->FBind(PsymByName(rule, schema ? "s0" : "a0"), compared_columns);
					model->FBind(PsymByName(rule, schema ? "s1" : "a1"),
						0 == shape ? compared_columns : other);
					other->Release();
				}
				const BOOL admitted = CDSLConstraintChecker(mp).FCheck(rule, model);
				const BOOL expected = relation ? shape < 2 || (!exact && 3 == shape)
					: !exact || 2 != shape;
				if (admitted != expected)
					GPOS_TRACE_FORMAT("capture %s exact=%d shape=%lu admitted=%d",
						equality, exact, shape, admitted);
				ok &= admitted == expected;
				model->Release();
			}
			rule->Release();
		}
	}
	first_filter->Release(); same_filter->Release(); different_filter->Release();
	alias_filter->Release(); different_alias_filter->Release();
	correlated_filter->Release();
	compared_columns->Release();
	right_one->Release(); right_two->Release();
	one->Release(); two->Release(); left->Release(); right->Release();
	return ok ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_SliceCompose()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *rule = PdslruleParseLocal(mp,
		"Limit<n0 n1>(Limit<n2 n3>(Input<t0>))|Limit<n4 n5>(Input<t1>)|"
		"t1 := t0;SliceCompose(n0,n1,n2,n3,n4,n5)");
	if (nullptr == rule)
	{
		return GPOS_FAILED;
	}
	CDSLSymbolArray *syms = (*rule->Pdrgpcon())[0]->Pdrgpsym();
	CColRefArray *cols = nullptr;
	CExpression *input = fix.PexprLogicalGet("slice_input", 1, &cols);
	CDSLConstraintChecker checker(mp);
	GPOS_RESULT status = GPOS_OK;
	// Exhaustive small slices, including zero counts and offsets past the
	// inner end. Compare membership directly, not just the arithmetic formula.
	for (ULONG code = 0; code < 256; code++)
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		model->FBind(PsymByName(rule, "t0"), input);
		LINT values[4];
		for (ULONG i = 0; i < 4; i++)
		{
			values[i] = (code >> (2 * i)) & 3;
			CExpression *value = CUtils::PexprScalarConstInt8(mp, values[i]);
			model->FBind((*syms)[i], value);
			value->Release();
		}
		if (!checker.FCheck(rule, model) || !checker.FCheck(rule, model))
		{
			model->Release();
			status = GPOS_FAILED;
			break;
		}
		CDSLInstantiator instantiator(mp);
		CExpression *target = instantiator.PexprInstantiate(rule, model);
		if (nullptr == target || COperator::EopLogicalLimit != target->Pop()->Eopid())
		{
			CRefCount::SafeRelease(target);
			model->Release();
			status = GPOS_FAILED;
			break;
		}
		auto number = [](CExpression *expr) {
			return dynamic_cast<gpnaucrates::IDatumInt8 *>(
				CScalarConst::PopConvert(expr->Pop())->GetDatum())->Value();
		};
		const LINT offset = number((*target)[1]);
		const LINT count = number((*target)[2]);
		for (LINT row = 0; row < 12; row++)
		{
			const BOOL nested = row >= values[3] && row < values[3] + values[2] &&
				row >= values[3] + values[1] && row < values[3] + values[1] + values[0];
			if (nested != (row >= offset && row < offset + count))
			{
				status = GPOS_FAILED;
			}
		}
		target->Release();
		model->Release();
	}
	// Invalid inputs never manufacture a result. Validate already-bound
	// outputs too: a constructive constraint cannot overwrite a source fact.
	for (ULONG kind = 0; kind < 8; kind++)
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		for (ULONG i = 0; i < 4; i++)
		{
			if (kind == 4 && i == 0)
			{
				continue;
			}
			LINT value = 2;
			if (kind == 0 && i == 0) value = -1;
			if (kind == 3 && i == 3) value = gpos::lint_max;
			CExpression *expr = kind == 2 && i == 0
				? CUtils::PexprScalarIdent(mp, (*cols)[0])
				: (kind == 7 && i == 0
					? CUtils::PexprScalarConstInt4(mp, 2)
					: CUtils::PexprScalarConstInt8(mp, value, kind == 1 && i == 0));
			model->FBind((*syms)[i], expr);
			expr->Release();
		}
		if (kind == 5 || kind == 6)
		{
			CExpression *wrong = CUtils::PexprScalarConstInt8(mp, 99);
			model->FBind((*syms)[kind - 1], wrong);
			wrong->Release();
		}
		if (checker.FCheck(rule, model) ||
			(kind == 5 && model->PexprScalar((*syms)[5])) ||
			(kind == 6 && model->PexprScalar((*syms)[4]))) status = GPOS_FAILED;
		model->Release();
	}
	const LINT boundaries[][6] = {
		{gpos::lint_max, 0, gpos::lint_max, 0, gpos::lint_max, 0},
		{3, 5, 10, gpos::lint_max - 5, 3, gpos::lint_max},
		{4, gpos::lint_max, 3, 0, 0, gpos::lint_max},
	};
	for (const auto &values : boundaries)
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		for (ULONG i = 0; i < 6; i++)
		{
			CExpression *value = CUtils::PexprScalarConstInt8(mp, values[i]);
			model->FBind((*syms)[i], value);
			value->Release();
		}
		if (!checker.FCheck(rule, model)) status = GPOS_FAILED;
		model->Release();
	}
	input->Release();
	rule->Release();
	return status;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_DeterministicSubqueryBoundary()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	// Checker fixtures, not asserted rewrite equivalences. Property annotations
	// precede constructors so the target predicate is not already materialized.
	const CHAR *rules[] = {
		"Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0);Deterministic(p0)",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"Deterministic(p1);TableEq(t1,t0);PredicateEq(p1,p0);AttrsEq(a1,a0)",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"Deterministic(p1);TableEq(t1,t0);PredicateNotTrue(p2,p0);"
		"PredicateAnd(p1,p2,p0);AttrsEq(a1,a0)",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"ErrorFree(p1);TableEq(t1,t0);PredicateNotTrue(p2,p0);"
		"PredicateAnd(p1,p2,p0);AttrsEq(a1,a0)",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"Deterministic(p1);ErrorFree(p1);TableEq(t1,t0);"
		"PredicateAnd(p2,p0,p0);PredicateNotTrue(p1,p2);AttrsEq(a1,a0)",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"Deterministic(p1);t1 := t0;p1 := p0;a1 := a0",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"ErrorFree(p1);t1 := t0;p2 := NotTrue(p0);p1 := And(p2,p0);a1 := a0",
		"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
		"Deterministic(p1);ErrorFree(p1);t1 := t0;"
		"p2 := And(p0,p0);p1 := NotTrue(p2);a1 := a0",
	};
	CColRefArray *pdrgpcr = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("deterministic_input", 1, &pdrgpcr);
	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres = GPOS_OK;
	// EXISTS observes slice cardinality, not the potentially arbitrary row.
	// A scalar LIMIT 1 can be error-free while its selected row still varies.
	for (ULONG kind = 0; kind < 11; ++kind)
	{
		CExpression *pexprPredicate = nullptr;
		if (1 == kind || 4 == kind || 8 <= kind)
		{
			pexprGet->AddRef();
			CExpression *pexprLimit = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalLimit(mp, GPOS_NEW(mp) COrderSpec(mp),
					true, true, false), pexprGet,
				CUtils::PexprScalarConstInt8(mp, 10 == kind ? -1 : 0),
				9 == kind ? CUtils::PexprScalarIdent(mp, (*pdrgpcr)[0])
					: CUtils::PexprScalarConstInt8(mp, 8 == kind ? -1 : 1));
			if (4 == kind || 8 <= kind)
				pexprPredicate = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubqueryExists(mp), pexprLimit);
			else
			{
				CExpression *pexprSubquery = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubquery(mp, (*pdrgpcr)[0], false, false), pexprLimit);
				pexprPredicate = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarNullTest(mp), pexprSubquery);
			}
		}
		else if (7 == kind)
		{
			pexprPredicate = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CScalarSubqueryExists(mp), CUtils::PexprScalarConstInt4(mp, 1));
		}
		else if (2 == kind || 3 == kind || 5 == kind || 6 == kind)
		{
			CExpression *pred = fix.PexprEqPred((*pdrgpcr)[0], (*pdrgpcr)[0]);
			if (5 == kind)
			{
				pred->Release();
				pred = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarCmp(mp,
						GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100402),
						GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("=")), IMDType::EcmptEq),
					CUtils::PexprScalarIdent(mp, (*pdrgpcr)[0]), CUtils::PexprScalarConstInt4(mp, 7));
			}
			if (6 == kind)
			{
				pred->Release();
				pexprGet->AddRef();
				pred = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CScalarSubqueryExists(mp), pexprGet);
			}
			CExpression *input = fix.PexprLogicalSelect(pexprGet, pred);
			pred->Release();
			COperator *op = 3 == kind
				? static_cast<COperator *>(GPOS_NEW(mp) CScalarSubqueryNotExists(mp))
				: GPOS_NEW(mp) CScalarSubqueryExists(mp);
			pexprPredicate = GPOS_NEW(mp) CExpression(mp, op, input);
		}
		else
		{
			pexprPredicate = fix.PexprEqPred((*pdrgpcr)[0], (*pdrgpcr)[0]);
		}
		// Function metadata alone also admits the unordered scalar subquery;
		// the observation-aware guard must still reject its row-valued demand.
		if (7 != kind) GPOS_UNITTEST_ASSERT(!pexprPredicate->DeriveHasNonScalarFunction());
		if (5 != kind && 7 != kind)
			GPOS_UNITTEST_ASSERT(IMDFunction::EfsImmutable ==
				pexprPredicate->DeriveScalarFunctionProperties()->Efs());
		for (const CHAR *rule : rules)
		{
			const BOOL needsRepeatable = std::string(rule).find("Deterministic(") != std::string::npos;
			CDSLRule *prule = PdslruleParseLocal(mp, rule);
			GPOS_UNITTEST_ASSERT(nullptr != prule);
			for (ULONG bound = 0; bound < 2; ++bound)
			{
				CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
				BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprGet,
					PsymByName(prule, "a0"), (*pdrgpcr)[0], mp);
				if (bound)
				{
					pmodel->FBind(PsymByName(prule, "p0"), pexprPredicate);
				}
				if (checker.FCheck(prule, pmodel) !=
					(bound && (0 == kind || (1 == kind && !needsRepeatable) ||
					 2 == kind || 3 == kind || 4 == kind || 6 == kind)))
				{
					eres = GPOS_FAILED;
				}
				pmodel->Release();
			}
			prule->Release();
		}
		pexprPredicate->Release();
	}
	pexprGet->Release();
	return eres;
}

static GPOS_RESULT
EresOutputAttrs(BOOL fHasKey)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, "Input<t0>|Filter<p0 a0>(Input<t1>)|"
			"OutputAttrs(a0,t0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fHasKey
		? fix.PexprLogicalGet("keyed_output", 3, &pdrgpcrOut, 0 /*key*/)
		: fix.PexprLogicalGet("unkeyed_output", 3, &pdrgpcrOut);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	pmodel->FBind(PsymByName(prule, "t0"), pexprGet);

	CDSLConstraintChecker checker(mp);
	const BOOL fHolds = checker.FCheck(prule, pmodel);
	const GPOS_RESULT eres = fHolds ? GPOS_OK : GPOS_FAILED;
	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_OutputAttrsAdmit()
{
	return EresOutputAttrs(true);
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_OutputAttrsAdmitWithoutKey()
{
	return EresOutputAttrs(false);
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_UniqueAdmitThroughJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, "Proj*<a0 s0>(Input<t0>)|Input<t1>|Unique(t0,a0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrLeft = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("left_t", 2, &pdrgpcrLeft, 0 /*key*/);
	CTableDescriptor *ptabdescRight = fix.PtabdescCreate("right_t", 2);
	CBitSet *pbsRightKey = GPOS_NEW(mp) CBitSet(mp);
	(void) pbsRightKey->ExchangeSet(0);
	(void) pbsRightKey->ExchangeSet(1);
	(void) ptabdescRight->FAddKeySet(pbsRightKey);
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprRightGet =
		fix.PexprLogicalGet(ptabdescRight, "right_t", &pdrgpcrRight);
	CExpression *pexprFixed = fix.PexprEqConst((*pdrgpcrRight)[1], 7);
	CExpression *pexprRight =
		fix.PexprLogicalSelect(pexprRightGet, pexprFixed);
	CExpression *pexprJoinPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalInnerJoin(pexprLeft, pexprRight, pexprJoinPred);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprJoin,
					 PsymByName(prule, "a0"), (*pdrgpcrLeft)[0], mp);
	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_OK : GPOS_FAILED;

	// Adding a column from the other input does not invalidate the anchor-key
	// proof. The left key still identifies at most one left row and the filtered
	// composite right key permits at most one match for its join column.
	CDSLModel *pmodelCombined = GPOS_NEW(mp) CDSLModel(mp);
	pmodelCombined->FBind(PsymByName(prule, "t0"), pexprJoin);
	CColRefArray *pdrgpcrCombined = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrCombined->Append((*pdrgpcrLeft)[0]);
	pdrgpcrCombined->Append((*pdrgpcrRight)[0]);
	pmodelCombined->FBind(PsymByName(prule, "a0"), pdrgpcrCombined);
	pdrgpcrCombined->Release();
	if (!checker.FCheck(prule, pmodelCombined))
	{
		eres = GPOS_FAILED;
	}

	pmodelCombined->Release();
	pmodel->Release();
	pexprJoin->Release();
	pexprJoinPred->Release();
	pexprRight->Release();
	pexprFixed->Release();
	pexprRightGet->Release();
	pexprLeft->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_UniqueAdmitOnFixedKey()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|Unique(t0,a0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CTableDescriptor *ptabdesc = fix.PtabdescCreate("t0", 3);
	CBitSet *pbsKey = GPOS_NEW(mp) CBitSet(mp);
	(void) pbsKey->ExchangeSet(0);
	(void) pbsKey->ExchangeSet(1);
	(void) ptabdesc->FAddKeySet(pbsKey);
	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet(ptabdesc, "t0", &pdrgpcrOut);
	CExpression *pexprPred = fix.PexprEqConst((*pdrgpcrOut)[0], 10);
	CExpression *pexprSelect = fix.PexprLogicalSelect(pexprGet, pexprPred);
	pexprPred->Release();

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	// c1 is not a key by itself, but together with fixed c0 it covers the
	// composite key (c0,c1), so c1 is unique within the selected rows.
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprSelect,
					 PsymByName(prule, "a0"), (*pdrgpcrOut)[1], mp);
	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_OK : GPOS_FAILED;

	pmodel->Release();
	pexprSelect->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	AttrsSub(a0,t0)
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLConstraintTest::EresUnittest_AttrsSubAdmit()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|AttrsSub(a0,t0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 3, &pdrgpcrOut);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	// a0 bound to c0 (which IS in t0's output) => subset holds
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprGet,
					 PsymByName(prule, "a0"), (*pdrgpcrOut)[0], mp);

	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_OK : GPOS_FAILED;

	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_AttrsSubReject()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|AttrsSub(a0,t0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	// t0 is a 2-column Get; a0 bound to a column from a DIFFERENT table => not a
	// subset of t0's output.
	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 2, &pdrgpcrOut);
	CColRefArray *pdrgpcrOther = nullptr;
	CExpression *pexprOther = fix.PexprLogicalGet("tX", 2, &pdrgpcrOther);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprGet,
					 PsymByName(prule, "a0"), (*pdrgpcrOther)[0], mp);

	CDSLConstraintChecker checker(mp);
	// must REJECT: foreign column is not in t0's output
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_FAILED : GPOS_OK;

	pmodel->Release();
	pexprGet->Release();
	pexprOther->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	AttrsSub(a0,a1)
//---------------------------------------------------------------------------
static GPOS_RESULT
EresAttrsSubAttrs(BOOL fReverse)
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp,
		"Filter<p1 a1>(Filter<p0 a0>(Input<t0>))|Input<t1>|"
		"AttrsSub(a0,a1);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 3, &pdrgpcrOut);
	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	pmodel->FBind(PsymByName(prule, "t0"), pexprGet);

	CColRefArray *pdrgpcrNarrow = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrNarrow->Append((*pdrgpcrOut)[0]);
	CColRefArray *pdrgpcrWide = GPOS_NEW(mp) CColRefArray(mp);
	pdrgpcrWide->Append((*pdrgpcrOut)[0]);
	pdrgpcrWide->Append((*pdrgpcrOut)[1]);
	pmodel->FBind(PsymByName(prule, "a0"),
				  fReverse ? pdrgpcrWide : pdrgpcrNarrow);
	pmodel->FBind(PsymByName(prule, "a1"),
				  fReverse ? pdrgpcrNarrow : pdrgpcrWide);
	pdrgpcrWide->Release();
	pdrgpcrNarrow->Release();

	CDSLConstraintChecker checker(mp);
	const BOOL fHolds = checker.FCheck(prule, pmodel);
	const GPOS_RESULT eres = fReverse == fHolds ? GPOS_FAILED : GPOS_OK;

	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_AttrsSubAttrsAdmit()
{
	return EresAttrsSubAttrs(false /*fReverse*/);
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_AttrsSubAttrsReject()
{
	return EresAttrsSubAttrs(true /*fReverse*/);
}

//---------------------------------------------------------------------------
//	Unique(t0,a0)
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLConstraintTest::EresUnittest_UniqueAdmit()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|Unique(t0,a0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	// t0 with column 0 registered as a unique key
	CTableDescriptor *ptabdesc = fix.PtabdescCreate("t0", 3, 0 /*ulKeyCol*/);
	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet(ptabdesc, "t0", &pdrgpcrOut);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	// a0 bound to the key column
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprGet,
					 PsymByName(prule, "a0"), (*pdrgpcrOut)[0], mp);

	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_OK : GPOS_FAILED;

	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_UniqueReject()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|Unique(t0,a0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	// t0 with NO key registered
	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 3, &pdrgpcrOut);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprGet,
					 PsymByName(prule, "a0"), (*pdrgpcrOut)[0], mp);

	CDSLConstraintChecker checker(mp);
	// must REJECT: no key collection => uniqueness cannot be confirmed
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_FAILED : GPOS_OK;

	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

//---------------------------------------------------------------------------
//	NotNull(t0,a0)
//---------------------------------------------------------------------------
GPOS_RESULT
CDSLConstraintTest::EresUnittest_NotNullAdmit()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|NotNull(t0,a0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	// default fixture columns are non-nullable
	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet("t0", 3, &pdrgpcrOut);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprGet,
					 PsymByName(prule, "a0"), (*pdrgpcrOut)[0], mp);

	CDSLConstraintChecker checker(mp);
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_OK : GPOS_FAILED;

	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_NotNullThroughLeftJoin()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|NotNull(t0,a0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	CColRefArray *pdrgpcrLeft = nullptr;
	CColRefArray *pdrgpcrRight = nullptr;
	CExpression *pexprLeft =
		fix.PexprLogicalGet("left_t", 2, &pdrgpcrLeft);
	CExpression *pexprRight =
		fix.PexprLogicalGet("right_t", 2, &pdrgpcrRight);
	CExpression *pexprPred =
		fix.PexprEqPred((*pdrgpcrLeft)[0], (*pdrgpcrRight)[0]);
	CExpression *pexprJoin =
		fix.PexprLogicalLeftOuterJoin(pexprLeft, pexprRight, pexprPred);

	CDSLConstraintChecker checker(mp);
	CDSLModel *pmodelLeft = GPOS_NEW(mp) CDSLModel(mp);
	BindTableAndAttr(pmodelLeft, PsymByName(prule, "t0"), pexprJoin,
					 PsymByName(prule, "a0"), (*pdrgpcrLeft)[0], mp);
	BOOL fLeftAdmitted = checker.FCheck(prule, pmodelLeft);
	pmodelLeft->Release();

	CDSLModel *pmodelRight = GPOS_NEW(mp) CDSLModel(mp);
	BindTableAndAttr(pmodelRight, PsymByName(prule, "t0"), pexprJoin,
					 PsymByName(prule, "a0"), (*pdrgpcrRight)[0], mp);
	BOOL fRightRejected = !checker.FCheck(prule, pmodelRight);
	pmodelRight->Release();

	pexprJoin->Release();
	pexprPred->Release();
	pexprRight->Release();
	pexprLeft->Release();
	prule->Release();
	return fLeftAdmitted && fRightRejected ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_NotNullReject()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);

	CDSLRule *prule = PdslruleParseLocal(
		mp, "Filter<p0 a0>(Input<t0>)|Input<t1>|NotNull(t0,a0);TableEq(t1,t0)");
	if (nullptr == prule)
	{
		return GPOS_FAILED;
	}

	// t0 with NULLABLE columns
	CTableDescriptor *ptabdesc =
		fix.PtabdescCreate("t0", 3, gpos::ulong_max /*no key*/, true /*nullable*/);
	CColRefArray *pdrgpcrOut = nullptr;
	CExpression *pexprGet = fix.PexprLogicalGet(ptabdesc, "t0", &pdrgpcrOut);

	CDSLModel *pmodel = GPOS_NEW(mp) CDSLModel(mp);
	BindTableAndAttr(pmodel, PsymByName(prule, "t0"), pexprGet,
					 PsymByName(prule, "a0"), (*pdrgpcrOut)[0], mp);

	CDSLConstraintChecker checker(mp);
	// must REJECT: bound column is nullable
	GPOS_RESULT eres = checker.FCheck(prule, pmodel) ? GPOS_FAILED : GPOS_OK;

	pmodel->Release();
	pexprGet->Release();
	prule->Release();
	return eres;
}

GPOS_RESULT
CDSLConstraintTest::EresUnittest_NullRejectingBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fix(mp);
	CColRefArray *columns = nullptr;
	CExpression *input = fix.PexprLogicalGet("nullable_input", 2, &columns);
	for (ULONG i = 0; i < columns->Size(); i++)
		(*columns)[i]->MarkAsUsed();
	// Use a native null test: this fixture deliberately gives comparison
	// operators conservative non-strict metadata.
	CExpression *predicate = CUtils::PexprNegate(mp, fix.PexprPredAtom((*columns)[0]));
	CExpression *source = fix.PexprLogicalSelect(input, predicate);
	BOOL valid = true;
	for (BOOL checkFirst : {false, true})
	for (BOOL notTrue : {false, true})
	for (BOOL empty : {false, true})
	{
		const std::string check = "PredicateNullRejecting(p1,a2)";
		const std::string metadata = empty ? "AttrsEmpty(a2)" : "OutputAttrs(a2,t0)";
		const std::string text =
			"Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
			"t1 := t0;a1 := a0;p1 := " + std::string(notTrue ? "NotTrue(p0);" : "p0;") +
			(checkFirst ? check + ";" + metadata : metadata + ";" + check);
		CDSLRule *rule = PdslruleParseLocal(mp, text.c_str());
		if (nullptr == rule)
		{
			valid = false;
			continue;
		}
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		CDSLMatcher matcher(mp, rule);
		CDSLConstraintChecker checker(mp);
		const BOOL matched = matcher.FMatch(rule->PfragSrc()->PopRoot(), source, model);
		ULONG failed = gpos::ulong_max;
		const BOOL accepted = matched && checker.FCheck(rule, model, nullptr, &failed);
		// IS NOT NULL rejects NULL; IS NOT TRUE accepts it. An empty null-extension
		// domain cannot establish null rejection, even for a well-formed predicate.
		const BOOL expected = matched && accepted == (!notTrue && !empty);
		if (!expected)
			GPOS_TRACE_FORMAT("null rejection checkFirst=%d notTrue=%d empty=%d matched=%d failed=%lu",
				checkFirst, notTrue, empty, matched, failed);
		valid &= expected;
		model->Release();
		rule->Release();
	}
	source->Release();
	predicate->Release();
	input->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

// EOF
