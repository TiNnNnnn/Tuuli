//---------------------------------------------------------------------------
// Cardinality experiment tests.
//---------------------------------------------------------------------------
#include "unittest/gpopt/dsl/CDSLStatsExperimentTest.h"
#include "gpopt/operators/CLogicalGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGbAggDeduplicate.h"

#include <sstream>
#include <cstdlib>
#include <limits>

#include "gpos/common/CAutoRef.h"
#include "gpos/memory/CAutoMemoryPool.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpos/test/CUnittest.h"
#include "gpos/task/CAutoTraceFlag.h"

#include "gpopt/dsl/CDSLStatsExperiment.h"
#include "gpopt/dsl/CDSLPlanTemplate.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/operators/CPatternLeaf.h"
#include "gpopt/base/CDrvdPropRelational.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/base/CCTEInfo.h"
#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/operators/CLogicalCTEProducer.h"
#include "gpopt/base/COrderSpec.h"
#include "gpopt/base/CColumnFactory.h"
#include "gpopt/xforms/CXformUtils.h"
#include "naucrates/traceflags/traceflags.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarArray.h"
#include "gpopt/operators/CScalarArrayCmp.h"
#include "naucrates/base/CDatumInt4GPDB.h"
#include "gpopt/operators/CScalarCast.h"
#include "gpopt/operators/CScalarCoalesce.h"
#include "gpopt/operators/CScalarSortGroupClause.h"
#include "gpopt/operators/CScalarFunc.h"
#include "gpopt/operators/CScalarOp.h"
#include "naucrates/md/CMDIdGPDB.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubqueryNotExists.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/operators/CScalarSubqueryAll.h"
#include "gpopt/operators/CLogicalUnionAll.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CLogicalAssert.h"
#include "gpopt/operators/CScalarAssertConstraint.h"
#include "gpopt/operators/CScalarAssertConstraintList.h"
#include "gpopt/operators/CLogicalInnerCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoin.h"
#include "gpopt/operators/CLogicalInnerApply.h"
#include "gpopt/operators/CLogicalLeftOuterCorrelatedApply.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/search/CGroup.h"
#include "gpopt/search/CGroupExpression.h"
#include "gpopt/search/CGroupProxy.h"
#include "gpopt/search/CMemo.h"
#include "naucrates/statistics/CStatistics.h"
#include "naucrates/base/CDatumInt2GPDB.h"
#include "naucrates/base/CDatumGenericGPDB.h"
#include "unittest/gpopt/dsl/CDSLTestFixture.h"

using namespace gpopt;

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest()
{
	CUnittest tests[] = {
		GPOS_UNITTEST_FUNC(
			CDSLStatsExperimentTest::EresUnittest_ResolveSPJBoundaries),
		GPOS_UNITTEST_FUNC(
			CDSLStatsExperimentTest::EresUnittest_ExpressionFingerprintRoundTrip),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_StrictInput),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_InputContextDoesNotDeriveStats),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_ConstantInputContext),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_SetOpInputContext),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_CachedLogicalContext),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_ShapesAndBindings),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_PlanTemplateContext),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_SubquerySlices),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_PlanTemplateSymbols),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_PlanTemplateLeafLayout),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_PlanTemplateSharedInputs),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_RouteTemplateContext),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_PlanTemplateExpressions),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_WindowMetadata),
		GPOS_UNITTEST_FUNC(CDSLStatsExperimentTest::EresUnittest_RehashAlreadyEquivalentGroups),
	};
	return CUnittest::EresExecute(tests, GPOS_ARRAY_SIZE(tests));
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_PlanTemplateSharedInputs()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *columns = nullptr;
	CExpression *table = fixture.PexprLogicalGet("shared_input", 2, &columns);
	// Registering a producer derives stats; use VALUES without synthetic table stats.
	columns->AddRef();
	CExpression *source = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, GPOS_NEW(mp) IDatum2dArray(mp)));
	CCTEInfo *info = COptCtxt::PoctxtFromTLS()->Pcteinfo();
	const ULONG id = info->next_id();
	CExpression *producer = CXformUtils::PexprAddCTEProducer(mp, id, columns, source);
	const IStatistics *producer_stats = producer->Pstats();
	const CColRefArray *ports = CLogicalCTEProducer::PopConvert(producer->Pop())->Pdrgpcr();
	columns->AddRef();
	CExpression *first = CXformUtils::PexprCTEConsumer(mp, id, columns);
	CColRefArray *second_columns = CUtils::PdrgpcrCopy(mp, columns);
	CColRefArray *reversed = GPOS_NEW(mp) CColRefArray(mp);
	reversed->Append((*second_columns)[1]);
	reversed->Append((*second_columns)[0]);
	CExpression *second = CXformUtils::PexprCTEConsumer(mp, id, reversed);
	CExpression *predicate = CUtils::PexprScalarConstBool(mp, true);
	CExpression *join = fixture.PexprLogicalInnerJoin(first, second, predicate);
	CExpression *anchor = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalCTEAnchor(mp, id), join);
	const auto column = [](const CColRef *col) {
		return "{\"id\":" + std::to_string(col->Id()) +
			",\"type\":\"0.23.1.0\",\"typmod\":-1}";
	};
	const auto layout = [&](const CColRefArray *cols) {
		return "\"output_layout\":[" + column((*cols)[0]) + ',' + column((*cols)[1]) + ']';
	};
	BOOL complete = false;
	const std::string snapshot = CDSLPlanTemplate::Serialize(mp, anchor, &complete);
	const std::string binding = "\"cte_id\":" + std::to_string(id);
	const std::string definition = binding + ",\"cte_producer\":";
	const size_t producer_offset = snapshot.find(definition);
	BOOL valid = complete && producer_offset != std::string::npos &&
		snapshot.find(definition, producer_offset + definition.size()) == std::string::npos &&
		snapshot.find(binding + ',' + layout(ports)) != std::string::npos &&
		snapshot.find(binding + ',' + layout(columns)) != std::string::npos &&
		snapshot.find(binding + ',' + layout(reversed)) != std::string::npos &&
		snapshot.find("\"orca_operator\":\"CLogicalCTEProducer\"") != std::string::npos &&
		snapshot.find("\"constant_rows\":[]") != std::string::npos &&
		(*ports)[0] != (*columns)[0] && producer_stats == producer->Pstats();
	// Capturing a consumer alone must not invent a scope or duplicate its definition.
	const std::string consumer = CDSLPlanTemplate::SerializeCaptured(mp, second);
	valid &= consumer.find(binding + ',' + layout(reversed)) != std::string::npos &&
		consumer.find("\"cte_producer\":") == std::string::npos;
	anchor->Release();
	predicate->Release();
	first->Release();
	second->Release();
	second_columns->Release();
	source->Release();
	table->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_WindowMetadata()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *get = fixture.PexprLogicalGet("window_metadata", 2, &cols);
	CExpression *base = CXformUtils::PexprWindowWithRowNumber(mp, get, cols);
	auto *base_op = CLogicalSequenceProject::PopConvert(base->Pop());
	const std::string unspecified = CDSLPlanTemplate::Serialize(mp, base);
	CWStringDynamic errors(mp);
	// Identity shape probes capture serialization only, not rewrite coverage.
	CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp,
		"Window<a0 o0 m0 w0>(Input<t0>)|Window<a1 o1 m1 w1>(Input<t1>)|"
		"t1 := t0;a1 := a0;o1 := o0;m1 := m0;w1 := w0", "EQ", &errors);
	BOOL valid = nullptr != rule &&
		unspecified.find("\"window_frames\":[{\"empty\":true}]") != std::string::npos &&
		unspecified.find("\"start_in_range_function\"") == std::string::npos;
	for (auto mode : {CWindowFrame::EfsRows, CWindowFrame::EfsRange, CWindowFrame::EfsGroups})
	{
		COrderSpecArray *orders = GPOS_NEW(mp) COrderSpecArray(mp);
		COrderSpec *order = GPOS_NEW(mp) COrderSpec(mp);
		for (ULONG i = 0; i < 2; ++i)
		{
			IMDId *comparison = (*cols)[i]->RetrieveType()->GetMdidForCmpType(
				i ? IMDType::EcmptG : IMDType::EcmptL);
			comparison->AddRef();
			order->Append(comparison, (*cols)[i], i ? COrderSpec::EntLast : COrderSpec::EntFirst);
		}
		orders->Append(order);
		orders->Append(GPOS_NEW(mp) COrderSpec(mp));
		CWindowFrameArray *frames = GPOS_NEW(mp) CWindowFrameArray(mp);
		auto *empty = const_cast<CWindowFrame *>(CWindowFrame::PwfEmpty());
		empty->AddRef();
		frames->Append(empty);
		frames->Append(GPOS_NEW(mp) CWindowFrame(mp, mode,
			CWindowFrame::EfbBoundedPreceding, CWindowFrame::EfbBoundedFollowing,
			CUtils::PexprScalarConstInt8(mp, 2), CUtils::PexprScalarConstInt8(mp, 3),
			CWindowFrame::EfesTies, 123, 456, 789, false, true));
		CExpression *first = (*(*base)[1])[0];
		first->AddRef();
		(*first)[0]->AddRef();
		CExpression *items = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp),
			first, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectElement(mp,
				COptCtxt::PoctxtFromTLS()->Pcf()->PcrCreate(
					CScalarProjectElement::PopConvert(first->Pop())->Pcr())), (*first)[0]));
		(*base)[0]->AddRef();
		base_op->Pds()->AddRef();
		CExpression *window = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSequenceProject(
			mp, base_op->Pspt(), base_op->Pds(), orders, frames), (*base)[0], items);
		const std::string snapshot = CDSLPlanTemplate::Serialize(mp, window);
		const std::string frame_prefix = "[{\"empty\":true},{\"empty\":false,\"mode\":" +
			std::to_string(mode) + ",\"leading\":1,\"trailing\":4,\"exclusion\":4,";
		valid &= snapshot.find("\"window_partition\":{\"kind\":\"hashed\"") != std::string::npos &&
			snapshot.find("\"window_frames\":" + frame_prefix) != std::string::npos &&
			snapshot.find("\"start_in_range_function\":123,\"end_in_range_function\":456,"
				"\"in_range_collation\":789,\"in_range_ascending\":false,\"in_range_nulls_first\":true")
				!= std::string::npos &&
			snapshot.find("\"value\":2") != std::string::npos &&
			snapshot.find("\"value\":3") != std::string::npos &&
			snapshot.find("\"null_treatment\":1") < snapshot.find("\"null_treatment\":0");
		if (rule)
		{
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			valid &= CDSLMatcher(mp, rule).FMatch(rule->PfragSrc()->PopRoot(), window, model);
			const std::string bindings = CDSLPlanTemplate::MatchedSourceBindings(rule, model);
			valid &= bindings.find("\"frames\":" + frame_prefix) != std::string::npos &&
				bindings.find("\"orders\":[[{\"column\":") != std::string::npos &&
				bindings.find("\"source_paths\":[\"r/m:0\"]") != std::string::npos &&
				bindings.find("\"source_paths\":[\"r/o:0\"]") != std::string::npos &&
				bindings.find("\"unsupported_payload\"") == std::string::npos &&
				bindings.rfind("\"complete\":true}") == bindings.size() - 16;
			const size_t begin = snapshot.find("\"window_orders\":") + 16;
			const size_t end = snapshot.find(",\"window_frames\":", begin);
			valid &= end != std::string::npos &&
				bindings.find("\"orders\":" + snapshot.substr(begin, end - begin)) != std::string::npos;
			CDSLModel *missing = GPOS_NEW(mp) CDSLModel(mp);
			for (ULONG i = 0; i < rule->PfragSrc()->Pdrgpsym()->Size(); ++i)
			{
				const auto *symbol = (*rule->PfragSrc()->Pdrgpsym())[i];
				if (EdslsymFrame != symbol->Esymkind() && model->PvalLookup(symbol))
					missing->FBind(symbol, model->PvalLookup(symbol));
			}
			const std::string absent = CDSLPlanTemplate::MatchedSourceBindings(rule, missing);
			valid &= absent.find("\"symbol\":\"m0\",\"kind\":\"m\",\"bound\":false,"
				"\"unsupported_payload\":true") != std::string::npos &&
				absent.rfind("\"complete\":false}") == absent.size() - 17;
			missing->Release();
			model->Release();
		}
		window->Release();
	}
	CRefCount::SafeRelease(rule);
	base->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_PlanTemplateLeafLayout()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *original = fixture.PexprLogicalGet("layout", 2, &cols);
	const auto column = [](const CColRef *col) {
		return "{\"id\":" + std::to_string(col->Id()) +
			",\"type\":\"0.23.1.0\",\"typmod\":-1}";
	};
	const std::string layout = "\"output_layout\":[" + column((*cols)[1]) + ',' + column((*cols)[0]) + ']';
	const auto reversed = [&]() {
		CColRefArray *array = GPOS_NEW(mp) CColRefArray(mp);
		array->Append((*cols)[1]);
		array->Append((*cols)[0]);
		return array;
	};
	CTableDescriptor *table = CLogicalGet::PopConvert(original->Pop())->Ptabdesc();
	table->AddRef();
	CExpression *get = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalGet(mp, GPOS_NEW(mp) CName(
			GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("layout_alias")), true),
			table, reversed(), false));
	const std::string artifact = CDSLPlanTemplate::Serialize(mp, get);
	BOOL valid = artifact.find(layout) != std::string::npos &&
		artifact.find("\"relation_mdid\":") != std::string::npos &&
		artifact.find("\"base_attribute_numbers\":[2,1]") != std::string::npos &&
		artifact.find("\"unique_keys\":[]") != std::string::npos &&
		artifact.find("\"output\":[" + column((*cols)[0]) + ',' + column((*cols)[1]) + ']') != std::string::npos;
	CColRefArray *key_columns = nullptr;
	CExpression *keyed = fixture.PexprLogicalGet("keyed_layout", 2, &key_columns, 1);
	valid &= CDSLPlanTemplate::Serialize(mp, keyed).find(
		"\"unique_keys\":[[" + column((*key_columns)[1]) + "]]") != std::string::npos;
	keyed->Release();
	// Positional maps may differ from each child's column-ID order.
	for (ULONG branches : {2U, 3U})
	{
		CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
		CColRef2dArray *maps = GPOS_NEW(mp) CColRef2dArray(mp);
		std::string expected = "\"setop_inputs\":[";
		for (ULONG i = 0; i < branches; ++i)
		{
			original->AddRef();
			children->Append(original);
			if (i) expected += ',';
			if (i % 2 == 0)
			{
				maps->Append(reversed());
				expected += '[' + column((*cols)[1]) + ',' + column((*cols)[0]) + ']';
			}
			else
			{
				cols->AddRef();
				maps->Append(cols);
				expected += '[' + column((*cols)[0]) + ',' + column((*cols)[1]) + ']';
			}
		}
		expected += ']';
		CExpression *set = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalUnionAll(mp, reversed(), maps), children);
		const std::string exported = CDSLPlanTemplate::Serialize(mp, set);
		valid &= exported.find(expected) != std::string::npos &&
			exported.find(layout) != std::string::npos && nullptr == set->Pstats();
		set->Release();
	}
	CColRefArray *inner_columns = nullptr;
	CExpression *inner = fixture.PexprLogicalGet("apply_layout", 2, &inner_columns);
	const std::pair<COperator::EOperatorId, const CHAR *> origins[] = {
		{COperator::EopScalarSubquery, "\"scalar\""},
		{COperator::EopScalarSubqueryAny, "\"any\""},
		{COperator::EopScalarSubqueryAll, "\"all\""},
		{COperator::EopScalarSubqueryExists, "\"exists\""},
		{COperator::EopScalarSubqueryNotExists, "\"not_exists\""},
		{COperator::EopSentinel, "null"}};
	for (const auto &origin : origins)
	{
		for (BOOL correlated : {false, true})
		{
			CColRefArray *selected = GPOS_NEW(mp) CColRefArray(mp);
			selected->Append((*inner_columns)[1]);
			selected->Append((*inner_columns)[0]);
			COperator *op = correlated
				? static_cast<COperator *>(GPOS_NEW(mp) CLogicalInnerCorrelatedApply(mp, selected, origin.first))
				: static_cast<COperator *>(GPOS_NEW(mp) CLogicalInnerApply(mp, selected, origin.first));
			get->AddRef();
			inner->AddRef();
			CExpression *apply = GPOS_NEW(mp) CExpression(mp, op, get, inner,
				CUtils::PexprScalarConstBool(mp, true));
			const std::string captured = CDSLPlanTemplate::Serialize(mp, apply);
			valid &= captured.find(std::string("\"apply_origin\":") + origin.second) != std::string::npos &&
				captured.find(std::string("\"apply_correlated\":") + (correlated ? "true" : "false")) != std::string::npos &&
				captured.find("\"apply_inner_columns\":[" + column((*inner_columns)[1]) + ',' +
					column((*inner_columns)[0]) + ']') != std::string::npos;
			apply->Release();
		}
	}
	inner->Release();
	{
		CColRefArray *keys = GPOS_NEW(mp) CColRefArray(mp);
		keys->Append((*cols)[0]);
		get->AddRef();
		CAutoRef<CExpression> dedup(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalGbAggDeduplicate(mp, reversed(), COperator::EgbaggtypeGlobal, keys),
			get, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp))));
		const std::string exported = CDSLPlanTemplate::Serialize(mp, dedup.Value());
		valid &= exported.find("\"dedup_key_columns\":[" + column((*cols)[0]) + ']') != std::string::npos;
	}
	for (auto stage : {COperator::EgbaggtypeGlobal, COperator::EgbaggtypeLocal})
	{
		const BOOL duplicates = stage == COperator::EgbaggtypeLocal;
		get->AddRef();
		CExpression *aggregate = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalGbAgg(mp, reversed(), stage, duplicates, nullptr),
			get, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp)));
		const std::string exported = CDSLPlanTemplate::Serialize(mp, aggregate);
		valid &= exported.find("\"grouping_columns\":[" + column((*cols)[1]) + ',' + column((*cols)[0]) + ']') != std::string::npos &&
			exported.find("\"minimal_grouping_columns\":null") != std::string::npos &&
			exported.find(stage == COperator::EgbaggtypeGlobal ? "\"aggregate_global\":true" : "\"aggregate_global\":false") != std::string::npos &&
			exported.find(duplicates ? "\"generates_duplicates\":true" : "\"generates_duplicates\":false") != std::string::npos &&
			exported.find("\"output_layout\":null") != std::string::npos;
		aggregate->Release();
	}
	// Stored VALUES are ordered observations, not derived statistics. Preserve
	// duplicates, NULLs and each datum's type rather than trusting the layout.
	// A zero-column relation has a known empty layout, not an unknown layout.
	for (BOOL empty : {false, true})
	{
		IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
		if (!empty)
			for (ULONG i = 0; i < 2; ++i)
			{
				IDatumArray *row = GPOS_NEW(mp) IDatumArray(mp);
				CExpression *scalar = CUtils::PexprScalarConstInt8(mp, 7);
				CScalarConst::PopConvert(scalar->Pop())->GetDatum()->AddRef();
				row->Append(CScalarConst::PopConvert(scalar->Pop())->GetDatum());
				scalar->Release();
				// Use a typed NULL without borrowing a statistics mapping.
				row->Append(GPOS_NEW(mp) CDatumInt2GPDB(
					GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT2_OID), 0, true));
				rows->Append(row);
			}
		CExpression *values = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalConstTableGet(mp, empty ? GPOS_NEW(mp) CColRefArray(mp) : reversed(),
				rows));
		const std::string exported = CDSLPlanTemplate::Serialize(mp, values);
		valid &= exported.find(empty ? "\"output_layout\":[]" : layout) != std::string::npos &&
			exported.find("\"relation_mdid\":") == std::string::npos;
		if (empty)
			valid &= exported.find("\"constant_rows\":[]") != std::string::npos;
		else
		{
			// A malformed int4 layout cannot erase observed int8/int2 types.
			// This snapshot is data only and must not authorize that source.
			const std::string row = "[{\"type\":\"0.20.1.0\",\"typmod\":-1,\"constant\":{\"kind\":\"int8\",\"is_null\":false,\"value_observed\":true,\"value\":7}},"
				"{\"type\":\"0.21.1.0\",\"typmod\":-1,\"constant\":{\"kind\":\"int2\",\"is_null\":true,\"value_observed\":true,\"value\":null}}]";
			valid &= exported.find("\"constant_rows\":[" + row + ',' + row + ']') != std::string::npos;
		}
		values->Release();
	}
	IDatum2dArray *one_row = GPOS_NEW(mp) IDatum2dArray(mp);
	one_row->Append(GPOS_NEW(mp) IDatumArray(mp));
	CExpression *unit = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, GPOS_NEW(mp) CColRefArray(mp), one_row));
	valid &= CDSLPlanTemplate::Serialize(mp, unit).find("\"constant_rows\":[[]]") != std::string::npos;
	unit->Release();
	CExpression *predicate = fixture.PexprEqConst((*cols)[0], 7);
	CExpression *filter = fixture.PexprLogicalSelect(get, predicate);
	valid &= CDSLPlanTemplate::Serialize(mp, filter).find("\"output_layout\":null") != std::string::npos &&
		nullptr == original->Pstats() && nullptr == get->Pstats() && nullptr == filter->Pstats();
	filter->Release();
	predicate->Release();
	get->Release();
	original->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_PlanTemplateSymbols()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *input = fixture.PexprLogicalGet("symbols", 1, &cols);
	BOOL valid = true;
	for (ULONG kind = 0; kind < 6; ++kind)
	{
		CExpression *comparison = fixture.PexprEqConst((*cols)[0], 7);
		COperator *op = comparison->Pop();
		if (0 == kind)
			op->AddRef();
		else if (1 == kind)
		{
			IMDId *id = CScalar::PopConvert(op)->MdIdOp();
			id->AddRef();
			op = GPOS_NEW(mp) CScalarOp(mp, id, nullptr,
				GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("same_name")));
		}
		else
		{
			IMDId *type = CScalar::PopConvert(op)->MdidType();
			type->AddRef();
			op = GPOS_NEW(mp) CScalarFunc(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 2 == kind ? 65 : 66),
				type, default_type_modifier,
				GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("same_name")), 4 == kind ? 1 : 0, 5 == kind);
		}
		comparison->Release();
		CExpression *call = GPOS_NEW(mp) CExpression(mp, op,
			CUtils::PexprScalarIdent(mp, (*cols)[0]), CUtils::PexprScalarConstInt4(mp, 7));
		CExpression *select = fixture.PexprLogicalSelect(input, call);
		const std::string before = CDSLStatsExperimentSnapshot::Fingerprint(mp, select);
		const std::string artifact = CDSLPlanTemplate::Serialize(mp, select);
		const size_t first = artifact.find("\"path\":\"s1/0\"");
		const size_t second = artifact.find("\"path\":\"s1/1\"");
		const size_t input_node = artifact.find("{\"path\":\"r/0\"", second);
		const std::string identity = kind < 2 ? "\"operator_mdid\":\"0.96.1.0\""
			: "\"function_mdid\":\"0." + std::to_string(2 == kind ? 65 : 66) + ".1.0\"";
		const BOOL matches = first != std::string::npos && second != std::string::npos && first < second &&
			artifact.substr(0, first).find(identity) != std::string::npos &&
			artifact.substr(first, second - first).find("\"operator\":\"CScalarIdent\"") != std::string::npos &&
			artifact.substr(second).find("\"operator\":\"CScalarConst\"") != std::string::npos &&
			artifact.substr(second).find("\"constant\":{\"kind\":\"int4\",\"is_null\":false,\"value_observed\":true,\"value\":7}") != std::string::npos &&
			(kind == 0) == (artifact.find("\"scalar_kind\":\"eq\"") != std::string::npos) &&
			(kind < 2 || artifact.substr(0, first).find(
				"\"function_format\":" + std::string(4 == kind ? "1" : "0") +
				",\"function_variadic\":" + (5 == kind ? "true" : "false")) != std::string::npos) &&
			input_node != std::string::npos &&
			artifact.substr(first, input_node - first).find("_mdid\"") == std::string::npos &&
			before == CDSLStatsExperimentSnapshot::Fingerprint(mp, select);
		if (!matches)
			GPOS_TRACE_FORMAT("Unexpected symbol metadata: %s", artifact.c_str());
		valid &= matches;
		select->Release();
		call->Release();
	}
	input->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_RouteTemplateContext()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *get = fixture.PexprLogicalGet("route", 1, &cols);
	CExpression *predicate = fixture.PexprEqConst((*cols)[0], 7);
	CExpression *select = fixture.PexprLogicalSelect(get, predicate);
	const std::string fingerprint = CDSLStatsExperimentSnapshot::Fingerprint(mp, select);
	const std::string config = "experiment: route\ntemplate_route: 7\n";
	CWStringDynamic errors(mp);
	BOOL valid = true;
	for (ULONG trial = 0; trial < 4; ++trial)
	{
		const std::string selection = 0 == trial ? "" :
			"template_root: " + std::string(3 == trial ? "r/99" : "r") +
			"\ntemplate_cuts: [r/0]\ntemplate_fingerprint: " +
			(2 == trial ? "0000000000000000" : fingerprint) + "\n";
		CDSLStatsExperimentSnapshot *snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp, (config + selection + "cardinalities:\n").c_str(), get, &errors);
		valid &= nullptr != snapshot;
		if (nullptr != snapshot)
		{
			const auto context = CDSLStatsExperimentSnapshot::RouteContext(select, snapshot, 7);
			valid &= CDSLStatsExperimentSnapshot::RouteContext(select, snapshot, 6) ==
				CDSLStatsExperimentSnapshot::RouteContext(select);
			valid &= context.find("\"template_route\":7") != std::string::npos;
			const std::string expected = 0 == trial ? "\"plan_template\":" :
				1 == trial ? "Filter<ValueBool(Call(h0,Args(Column(a2),Args(n0,Args())))) a0>(Input<t0>)" :
				2 == trial ? "route fingerprint mismatch" : "root path does not exist";
			valid &= context.find(expected) != std::string::npos;
			if (trial < 2)
				valid &= context.find("\"column_facts\":") != std::string::npos &&
					context.find("\"output\":[{\"id\":" + std::to_string((*cols)[0]->Id()) + ',') !=
					std::string::npos;
			valid &= nullptr == select->Pstats() && nullptr == get->Pstats();
		}
		GPOS_DELETE(snapshot);
	}
	// r/0 exists on the routed Select but not on the initial Get.
	// Reordering the same input still selects it, and a different input stays compact.
	for (const std::string &selector : {"template_fingerprint: " + fingerprint,
		std::string("template_source_tree: CLogicalSelect/2 CLogicalGet/0 CScalarCmp/2 "
					"CScalarIdent/0 CScalarConst/0")})
	{
		const auto request = "experiment: route\ntemplate_root: r/0\n" + selector + "\ncardinalities:\n";
		auto *by_input = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(mp, request.c_str(), get, &errors);
		valid &= nullptr != by_input;
		if (nullptr != by_input)
		{
			for (ULONG sequence : {6U, 7U})
			{
				const auto capture = CDSLStatsExperimentSnapshot::RouteContext(select, by_input, sequence);
				valid &= capture.find("\"template_route\":" + std::to_string(sequence)) != std::string::npos &&
					capture.find("\"plan_slice\":") != std::string::npos &&
					capture.find("\"status\":\"ok\"") != std::string::npos;
			}
			valid &= CDSLStatsExperimentSnapshot::RouteContext(get, by_input, 6) ==
				CDSLStatsExperimentSnapshot::RouteContext(get);
		}
		GPOS_DELETE(by_input);
	}
	for (const std::string bad : {
		"template_route: 0\n", "template_route: -1\n", "template_route: 1.0\n",
		"template_route: 184467440737095516160\n", "template_route: 1\ntemplate_route: 1\n",
		"template_fingerprint: 0000000000000000\n",
		"template_source_tree: CLogicalGet/0\n",
		"template_root: r\ntemplate_source_tree: CLogicalGet\n",
		"template_root: r\ntemplate_source_tree: CLogicalGet/1\n",
		"template_root: r\ntemplate_source_tree: CLogicalGet/0 CLogicalGet/0\n",
		"template_source_tree: CLogicalGet/0\ntemplate_root: r\ntemplate_route: 1\n",
		"template_route: 1\ntemplate_fingerprint: xyz\n",
		"template_route: 1\ntemplate_root: r\n"})
	{
		errors.Reset();
		CDSLStatsExperimentSnapshot *snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp, ("experiment: invalid\n" + bad + "cardinalities:\n").c_str(), get, &errors);
		valid &= nullptr == snapshot;
		GPOS_DELETE(snapshot);
	}
	select->Release();
	predicate->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_PlanTemplateExpressions()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *get = fixture.PexprLogicalGet("expressions", 1, &cols);
	BOOL ok = true;
	for (ULONG trial = 0; trial < 5; ++trial)
	{
		const ULONG arity = 0 == trial ? 1 : 2 == trial || 4 == trial ? 3 : 2;
		CExpressionArray *operands = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG i = 0; i < arity; ++i)
			operands->Append(fixture.PexprEqConst((*cols)[0], 7));
		CExpression *predicate = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBoolOp(mp, 0 == trial ? CScalarBoolOp::EboolopNot
				: 3 <= trial ? CScalarBoolOp::EboolopOr : CScalarBoolOp::EboolopAnd), operands);
		CExpression *select = fixture.PexprLogicalSelect(get, predicate);
		const std::string context = CDSLStatsExperimentSnapshot::InputContext(select);
		const std::string kind = 0 == trial ? "not" : 3 <= trial ? "or" : "and";
		ok &= std::string::npos != context.find("\"scalar_kind\":\"" + kind + "\"") &&
			std::string::npos != context.find("\"scalar_kind\":\"eq\"") &&
			nullptr == select->Pstats() && nullptr == predicate->Pstats();
		const std::string plan = CDSLPlanTemplate::Serialize(mp, select);
		ok &= std::string::npos != plan.find("\"scalar_kind\":\"" + kind + "\"") &&
			std::string::npos != plan.find("\"scalar_kind\":\"eq\"");
		std::string text, error;
		ok &= CDSLPlanTemplate::FSlice(mp, select, "r", {"r/0"}, &text, &error);
		ok &= error.empty();
		if (trial < 2 || 3 == trial)
		{
			// Equal leaf values are separate occurrences, not an inferred equality
			// requirement. N-ary AND/OR must not be reassociated by the exporter.
			ok &= text == (0 == trial ? "Filter<Not(ValueBool(Call(h0,Args(Column(a2),Args(n0,Args()))))) a0>(Input<t0>)"
				: 3 == trial ? "Filter<Or(ValueBool(Call(h0,Args(Column(a2),Args(n0,Args())))),ValueBool(Call(h1,Args(Column(a3),Args(n1,Args()))))) a0>(Input<t0>)"
				: "Filter<And(ValueBool(Call(h0,Args(Column(a2),Args(n0,Args())))),ValueBool(Call(h1,Args(Column(a3),Args(n1,Args()))))) a0>(Input<t0>)");
			CWStringDynamic parse_error(mp);
			CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp,
				(text + "|Input<t1>|TableEq(t1,t0)").c_str(), nullptr, &parse_error);
			CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
			ok &= nullptr != rule && CDSLMatcher(mp, rule).FMatch(
				rule->PfragSrc()->PopRoot(), select, model);
			model->Release();
			// Relational shape alone is insufficient: a plain atom is rejected.
			CExpression *atom = fixture.PexprEqConst((*cols)[0], 7);
			CExpression *plain = fixture.PexprLogicalSelect(get, atom);
			model = GPOS_NEW(mp) CDSLModel(mp);
			ok &= nullptr != rule && !CDSLMatcher(mp, rule).FMatch(
				rule->PfragSrc()->PopRoot(), plain, model);
			model->Release();
			plain->Release();
			atom->Release();
			CRefCount::SafeRelease(rule);
			ok &= std::string::npos != CDSLPlanTemplate::SliceArtifact(
				mp, select, "r", {"r/0"}).find("\"source_template\":\"" + text + "\"");
		}
		else
			ok &= text == "Filter<p0 a0 a1>(Input<t0>)";
		ok &= CDSLPlanTemplate::FSlice(mp, select, "r", {"r"}, &text, &error) &&
			text == "Input<t0>";
		select->Release();
		predicate->Release();
	}
	CColRefArray *right_cols = nullptr;
	CExpression *right = fixture.PexprLogicalGet("right", 1, &right_cols);
	CExpression *join_predicate = fixture.PexprEqPred((*cols)[0], (*right_cols)[0]);
	CExpression *join = fixture.PexprLogicalInnerJoin(get, right, join_predicate);
	CExpression *negated = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopNot),
		fixture.PexprEqConst((*cols)[0], 7));
	CExpression *select_join = fixture.PexprLogicalSelect(join, negated);
	CExpression *nested = fixture.PexprLogicalSelect(select_join, negated);
	std::string text, error;
	// Input can capture a join. Cutting there must not expose either join leaf.
	ok &= CDSLPlanTemplate::FSlice(mp, nested, "r", {"r/0/0"}, &text, &error) &&
		text == "Filter<Not(ValueBool(Call(h1,Args(Column(a5),Args(n1,Args()))))) a2>(Filter<Not(ValueBool(Call(h0,Args(Column(a4),Args(n0,Args()))))) a0>(Input<t0>))";
	ok &= CDSLPlanTemplate::FSlice(mp, nested, "r/0", {"r/0/0"}, &text, &error) &&
		text == "Filter<Not(ValueBool(Call(h0,Args(Column(a2),Args(n0,Args()))))) a0>(Input<t0>)";
	// Keeping a Join no longer hides expressions above or inside either branch.
	ok &= CDSLPlanTemplate::FSlice(mp, select_join, "r", {}, &text, &error) &&
		std::string::npos != text.find("Not(") &&
		std::string::npos != text.find("InnerJoin<");
	// A canonical child without scalar expansion must not erase its parent's
	// expression structure. Retain dedup, real aggregate and Limit/Sort views.
	for (ULONG trial = 0; trial < 3; ++trial)
	{
		CExpression *grouped = nullptr;
		if (trial < 2)
			grouped = fixture.PexprLogicalGbAgg(get, cols,
				trial ? fixture.PcrCreateInt4("maximum") : nullptr);
		else
		{
			COrderSpec *order = GPOS_NEW(mp) COrderSpec(mp);
			IMDId *compare = (*cols)[0]->RetrieveType()->GetMdidForCmpType(IMDType::EcmptL);
			compare->AddRef();
			order->Append(compare, (*cols)[0], COrderSpec::EntLast);
			get->AddRef();
			grouped = GPOS_NEW(mp) CExpression(mp,
				GPOS_NEW(mp) CLogicalLimit(mp, order, true, true, false), get,
				CUtils::PexprScalarConstInt8(mp, 0), CUtils::PexprScalarConstInt8(mp, 3));
		}
		std::string canonical;
		BOOL trial_ok = CDSLPlanTemplate::FSlice(mp, grouped, "r", {}, &canonical, &error);
		CExpression *filtered = fixture.PexprLogicalSelect(grouped, negated);
		const std::string fingerprint = CDSLStatsExperimentSnapshot::Fingerprint(mp, filtered);
		trial_ok &= CDSLPlanTemplate::FSlice(mp, filtered, "r", {}, &text, &error) &&
			error.empty() && text.find("Filter<Not(") == 0 &&
			text.find(">(" + canonical + ")") != std::string::npos;
		if (!trial_ok)
			std::cerr << "Canonical child: " << canonical << "; mixed: " << text
				<< "; error: " << error << std::endl;
		CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp,
			(text + "|Input<t1>|t1 := t0").c_str(), nullptr, nullptr);
		CExpression *atom = fixture.PexprEqConst((*cols)[0], 7);
		CExpression *plain = fixture.PexprLogicalSelect(grouped, atom);
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		trial_ok &= nullptr != rule && !CDSLMatcher(mp, rule).FMatch(
			rule->PfragSrc()->PopRoot(), plain, model);
		model->Release();
		CRefCount::SafeRelease(rule);
		plain->Release();
		atom->Release();
		trial_ok &= fingerprint == CDSLStatsExperimentSnapshot::Fingerprint(mp, filtered);
		trial_ok &= CDSLPlanTemplate::FSlice(mp, filtered, "r", {"r/0"}, &text, &error) &&
			text.find("Filter<Not(") == 0 &&
			text.find(">(Input<t0>)") != std::string::npos;
		filtered->Release();
		grouped->Release();
		if (!trial_ok)
			std::cerr << "Canonical composition trial " << trial << "; cut: " << text
				<< "; error: " << error << std::endl;
		ok &= trial_ok;
	}
	// Canonical wrappers must not hide expressions below them either. Keep
	// the wrapper's original symbols and stop exactly at the selected cut.
	for (ULONG aggregate = 0; aggregate < 2; ++aggregate)
	{
		CExpression *filtered = fixture.PexprLogicalSelect(get, negated);
		CExpression *wrapped = fixture.PexprLogicalGbAgg(filtered, cols,
			aggregate ? fixture.PcrCreateInt4("wrapped_maximum") : nullptr);
		BOOL trial_ok = CDSLPlanTemplate::FSlice(mp, wrapped, "r", {}, &text, &error) &&
			text.find(aggregate ? "Agg<" : "Proj*<") == 0 &&
			text.find("Filter<Not(") != std::string::npos;
		if (!trial_ok)
			std::cerr << "Lost child expression under canonical wrapper: " << text
				<< "; error: " << error << std::endl;
		trial_ok &= CDSLPlanTemplate::FSlice(mp, wrapped, "r", {"r/0"}, &text, &error) &&
			text.find("Filter<") == std::string::npos &&
			text.find(">(Input<t0>)") != std::string::npos;
		wrapped->Release();
		filtered->Release();
		ok &= trial_ok;
	}
	for (ULONG branches = 2; branches < 4; ++branches)
	{
		CExpression *filtered = fixture.PexprLogicalSelect(get, negated);
		CExpressionArray *inputs = GPOS_NEW(mp) CExpressionArray(mp);
		CColRef2dArray *input_cols = GPOS_NEW(mp) CColRef2dArray(mp);
		for (ULONG i = 0; i < branches; ++i)
		{
			filtered->AddRef();
			inputs->Append(filtered);
			cols->AddRef();
			input_cols->Append(cols);
		}
		cols->AddRef();
		CExpression *set = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalUnionAll(mp, cols, input_cols), inputs);
		BOOL trial_ok = CDSLPlanTemplate::FSlice(mp, set, "r", {}, &text, &error);
		const size_t first = text.find("Filter<Not(");
		// A binary native node has positional child correspondence. Folding a
		// three-way Union to two DSL nodes does not; leave that view opaque.
		trial_ok &= branches == 2
			? first != std::string::npos && text.find("Filter<Not(", first + 1) != std::string::npos
			: first == std::string::npos;
		if (!trial_ok)
			std::cerr << "Set frontier with " << branches << " branches: " << text
				<< "; error: " << error << std::endl;
		set->Release();
		filtered->Release();
		ok &= trial_ok;
	}
	nested->Release();
	select_join->Release();
	negated->Release();
	join->Release();
	join_predicate->Release();
	right->Release();
	get->Release();
	GPOS_UNITTEST_ASSERT(ok);
	return ok ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_SubquerySlices()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CAutoRef<CExpression> inner(fixture.PexprLogicalGet("leaf", 1));
	for (ULONG depth = 0; depth < 3; ++depth)
	{
		CAutoRef<CExpression> left(fixture.PexprLogicalGet("outer", 1));
		CAutoRef<CExpression> test(GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubqueryNotExists(mp), inner.Reset()));
		inner = fixture.PexprLogicalSelect(left.Value(), test.Value());
	}
	std::string text, error;
	// The rejected Exists alternatives must not consume symbols or cuts.
	GPOS_UNITTEST_ASSERT(CDSLPlanTemplate::FSlice(mp, inner.Value(), "r",
		{"r/1/1/1", "r/0"}, &text, &error));
	GPOS_UNITTEST_ASSERT(text ==
		"NotExists(Input<t0>,NotExists(Input<t1>,NotExists(Input<t2>,Input<t3>)))");
	GPOS_UNITTEST_ASSERT(CDSLPlanTemplate::FSlice(mp, inner.Value(), "r/1",
		{"r/1/1"}, &text, &error) && text == "NotExists(Input<t0>,Input<t1>)");
	for (const char *path : {"", "r/", "r//0", "r/0/", "r/01", "r/1a", "r/-1",
							"r/2", "r/18446744073709551616"})
	{
		GPOS_UNITTEST_ASSERT(!CDSLPlanTemplate::FValidateSelection(inner.Value(), path, {}, &error));
		GPOS_UNITTEST_ASSERT(error == "root path does not exist");
	}

	CAutoRef<CExpression> outer(fixture.PexprLogicalGet("lhs", 1));
	CAutoRef<CExpression> either(GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopOr),
		CUtils::PexprScalarConstBool(mp, false),
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), inner.Reset())));
	CAutoRef<CExpression> filter(fixture.PexprLogicalSelect(outer.Value(), either.Value()));
	GPOS_UNITTEST_ASSERT(CDSLPlanTemplate::FSlice(mp, filter.Value(), "r", {}, &text, &error));
	GPOS_UNITTEST_ASSERT(0 == text.find("Filter<") && text.find("Input<t0>") != std::string::npos);
	GPOS_UNITTEST_ASSERT(!CDSLPlanTemplate::FSlice(mp, filter.Value(), "r", {"r/1"}, &text, &error));
	GPOS_UNITTEST_ASSERT(error == "a cut path is not represented by the canonical DSL view");
	return GPOS_OK;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_PlanTemplateContext()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *get = fixture.PexprLogicalGet("outer", 1, &cols);
	CExpression *inner = fixture.PexprLogicalGet("inner", 1);
	CExpression *exists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), inner);
	CExpression *select = fixture.PexprLogicalSelect(get, exists);
	const std::string artifact =
		CDSLPlanTemplate::Serialize(mp, select);
	const std::string query_context =
		CDSLStatsExperimentSnapshot::InputContext(select, mp, true);
	const std::string candidate_context =
		CDSLStatsExperimentSnapshot::InputContext(select, mp, false);
	std::string selection_error;
	const BOOL selection_valid =
		CDSLPlanTemplate::FValidateSelection(
			select, "r", {"r/0", "r/1"}, &selection_error);
	std::string exists_slice;
	std::string exists_error;
	const BOOL exists_sliced = CDSLPlanTemplate::FSlice(
		mp, select, "r", {"r/0", "r/1"}, &exists_slice, &exists_error);
	CExpression *predicate = fixture.PexprEqConst((*cols)[0], 7);
	CExpression *plain_select = fixture.PexprLogicalSelect(get, predicate);
	CExpression *outer_predicate = fixture.PexprEqConst((*cols)[0], 8);
	CExpression *nested_select =
		fixture.PexprLogicalSelect(plain_select, outer_predicate);
	std::string sliced;
	std::string slice_error;
	const BOOL sliced_ok = CDSLPlanTemplate::FSlice(
		mp, plain_select, "r", {"r/0"}, &sliced, &slice_error);
	CColRefArray *right_cols = nullptr;
	CExpression *right = fixture.PexprLogicalGet("right", 1, &right_cols);
	CExpression *join_predicate =
		fixture.PexprEqPred((*cols)[0], (*right_cols)[0]);
	CExpression *join =
		fixture.PexprLogicalInnerJoin(get, right, join_predicate);
	std::string join_slice;
	std::string join_error;
	const BOOL join_sliced = CDSLPlanTemplate::FSlice(
		mp, join, "r", {"r/0", "r/1"}, &join_slice, &join_error);
	CColRefArray *grouping = GPOS_NEW(mp) CColRefArray(mp);
	grouping->Append((*cols)[0]);
	CExpression *dedup = fixture.PexprLogicalGbAgg(get, grouping);
	grouping->Release();
	std::string dedup_slice;
	std::string dedup_error;
	const BOOL dedup_sliced = CDSLPlanTemplate::FSlice(
		mp, dedup, "r", {"r/0"}, &dedup_slice, &dedup_error);
	CWStringDynamic request_errors(mp);
	CDSLStatsExperimentSnapshot *request =
		CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(mp,
			"experiment: template-selection\n"
			"discover: false\n"
			"template_root: r\n"
			"template_cuts: [r/0]\n"
			"cardinalities:\n",
			plain_select, &request_errors);
	const std::string requested_slice = nullptr == request ? "" :
		request->TemplateSelectionArtifact(plain_select);
	// Equal SQL names do not mean equal columns. Preserve native identities and
	// distinguish local inputs from correlations, including below a scalar query.
	const auto column = [](const CColRef *col) {
		return "{\"id\":" + std::to_string(col->Id()) +
			",\"type\":\"0.23.1.0\",\"typmod\":-1}";
	};
	const std::string local_column = column((*right_cols)[0]);
	const std::string outer_column = column((*cols)[0]);
	CExpression *correlated = fixture.PexprLogicalSelect(right, join_predicate);
	CColRef *first = fixture.PcrCreateInt4("value");
	CColRef *second = fixture.PcrCreateInt4("value");
	CExpression *project = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp),
		correlated, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp),
			CUtils::PexprScalarProjectElement(mp, second, CUtils::PexprScalarIdent(mp, (*cols)[0])),
			CUtils::PexprScalarProjectElement(mp, first, CUtils::PexprScalarIdent(mp, (*right_cols)[0]))));
	const std::string columns_artifact = CDSLPlanTemplate::Serialize(mp, project);
	std::string binding_template, binding_error, bindings;
	BOOL binding_facts = CDSLPlanTemplate::FSlice(mp, project, "r", {"r/0"},
		&binding_template, &binding_error, &bindings) &&
		bindings.find("\"symbol\":\"s0\",\"kind\":\"s\",\"bound\":true,\"columns\":[" +
			column(second) + ',' + column(first) + ']') != std::string::npos &&
		bindings.find(outer_column) != std::string::npos &&
		bindings.find(local_column) != std::string::npos &&
		bindings.find("\"symbol\":\"t0\",\"kind\":\"t\",\"bound\":true") != std::string::npos &&
		bindings.find("\"complete\":true}") != std::string::npos;
	const std::string bound_slice = CDSLPlanTemplate::SliceArtifact(mp, project, "r", {"r/0"}, true);
	binding_facts &= bound_slice.find("\"source_bindings\":" + bindings) != std::string::npos &&
		CDSLPlanTemplate::SliceArtifact(mp, project, "r", {"r/0"}).find("source_bindings") == std::string::npos;
	// Invalid selections cannot retain a previous successful binding snapshot.
	binding_facts &= !CDSLPlanTemplate::FSlice(mp, project, "r/99", {},
		&binding_template, &binding_error, &bindings) && bindings.empty() &&
		CDSLPlanTemplate::SliceArtifact(mp, project, "r/99", {}, true).find(
			"\"source_bindings\":null}") != std::string::npos;
	// Production rules use their own source symbols, not those of a slice's
	// temporary carrier. Observe the same matched model without rebuilding it.
	CWStringDynamic production_errors(mp);
	CDSLRule *production = CDSLRuleParser::PdslruleParse(mp,
		"Compute<e8 a8 s8>(Input<t8>)|Compute<e9 a9 s9>(Input<t9>)|"
		"t9 := t8;e9 := e8;a9 := a8;s9 := s8", "EQ", &production_errors);
	binding_facts &= nullptr != production;
	if (nullptr != production)
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		binding_facts &= CDSLMatcher(mp, production).FMatch(
			production->PfragSrc()->PopRoot(), project, model);
		const ULONG size = model->Size();
		const std::string actual = CDSLPlanTemplate::MatchedSourceBindings(production, model);
		binding_facts &= actual.find("\"symbol\":\"e8\",\"kind\":\"e\",\"bound\":true") != std::string::npos &&
			actual.find("\"symbol\":\"t8\",\"kind\":\"t\",\"bound\":true") != std::string::npos &&
			actual.find("\"symbol\":\"e9\"") == std::string::npos &&
			actual.find("\"complete\":true}") != std::string::npos && model->Size() == size;
		binding_facts &= actual.find("\"source_paths\":[\"r/e:0\"]") != std::string::npos &&
			actual.find("\"source_paths\":[\"r/0/t:0\"]") != std::string::npos;
		const std::string context = CDSLStatsExperimentSnapshot::BindingContext(production, model, true);
		binding_facts &= context.find("\"rule_hash\":\"" + std::string(production->SzIdentity()) + '"') != std::string::npos &&
			context.find("\"source_bindings\":" + actual) != std::string::npos &&
			CDSLStatsExperimentSnapshot::BindingContext(production, model).find("source_bindings") == std::string::npos;
		const std::string target_context = CDSLStatsExperimentSnapshot::BindingContext(production, model, true, project);
		binding_facts &= target_context.find("\"target_context\":{\"capture\":\"after_instantiation\","
			"\"scope\":\"constructed_rule_target\",\"fingerprint\":\"" +
			CDSLStatsExperimentSnapshot::Fingerprint(mp, project) + "\",\"plan_template\":" + columns_artifact) != std::string::npos &&
			target_context.find("\"construction\":" + CDSLPlanTemplate::ConstructedBindings(production, model)) != std::string::npos &&
			context.find("target_context") == std::string::npos &&
			CDSLStatsExperimentSnapshot::BindingContext(production, model, false, project).find("target_context") == std::string::npos &&
			CDSLStatsExperimentSnapshot::BindingContext(production, nullptr, true, project).find("target_context") == std::string::npos &&
			model->Size() == size;
		CExpression *partial_target = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternLeaf(mp));
		binding_facts &= CDSLPlanTemplate::SerializeCaptured(mp, partial_target) == "null" &&
			CDSLStatsExperimentSnapshot::BindingContext(production, model, true, partial_target).find("\"plan_template\":null,\"construction\":") != std::string::npos;
		partial_target->Release();
		model->Release();
		// Incomplete Memo bindings cannot masquerade as complete input trees.
		CDSLModel *incomplete = GPOS_NEW(mp) CDSLModel(mp);
		CExpression *leaf = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternLeaf(mp));
		for (ULONG i = 0; i < production->PfragSrc()->Pdrgpsym()->Size(); ++i)
		{
			const CDSLSymbol *symbol = (*production->PfragSrc()->Pdrgpsym())[i];
			if (EdslsymTable == symbol->Esymkind()) incomplete->FBind(symbol, leaf);
		}
		const std::string missing = CDSLPlanTemplate::MatchedSourceBindings(production, incomplete);
		binding_facts &= missing.find("\"expression\":null") != std::string::npos &&
			missing.find("\"bound\":false") != std::string::npos &&
			missing.find("\"complete\":false}") != std::string::npos;
		leaf->Release();
		incomplete->Release();
		production->Release();
	}
	CDSLRule *items = CDSLRuleParser::PdslruleParse(mp,
		"Compute<Item(n8,a7,Item(n7,a6,e8)) a8 s8>(Input<t8>)|"
		"Compute<e9 a9 s9>(Input<t9>)|t9 := t8;e9 := e8;a9 := a8;s9 := s8",
		"EQ", &production_errors);
	binding_facts &= nullptr != items;
	if (nullptr != items)
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		binding_facts &= CDSLMatcher(mp, items).FMatch(items->PfragSrc()->PopRoot(), project, model);
		const std::string actual = CDSLPlanTemplate::MatchedSourceBindings(items, model);
		binding_facts &= actual.find("\"source_paths\":[\"r/e:0/Item:0\"]") != std::string::npos &&
			actual.find("\"source_paths\":[\"r/e:0/Item:2/Item:0\"]") != std::string::npos &&
			actual.find("\"source_paths\":[\"r/e:0/Item:2/Item:2\"]") != std::string::npos &&
			actual.find("\"complete\":true}") != std::string::npos;
		model->Release();
		items->Release();
	}
	const auto item_has = [&columns_artifact](const char *path, const std::string &facts) {
		const size_t start = columns_artifact.find(std::string("\"path\":\"") + path + '"');
		if (std::string::npos == start)
			return false;
		const size_t end = columns_artifact.find("{\"path\":", start + 1);
		return std::string::npos != columns_artifact.substr(start, end - start).find(facts);
	};
	const BOOL column_facts =
		std::string::npos != columns_artifact.find("\"output\":[" + local_column + ',' +
			column(first) + ',' + column(second) + "],\"outer\":[" + outer_column + ']') &&
		item_has("s1/0", "\"used\":[" + outer_column + "],\"defined\":[" + column(second) + ']') &&
		item_has("s1/1", "\"used\":[" + local_column + "],\"defined\":[" + column(first) + ']') &&
		item_has("s1/0/0", "\"value_type\":\"0.23.1.0\",\"value_typmod\":-1") &&
		std::string::npos != CDSLPlanTemplate::Serialize(mp, plain_select).find(
			"\"output\":[" + outer_column + "],\"outer\":[]");
	project->AddRef();
	CExpression *correlated_exists = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSubqueryExists(mp), project);
	CExpression *outer_select = fixture.PexprLogicalSelect(get, correlated_exists);
	const std::string nested_artifact = CDSLPlanTemplate::Serialize(mp, outer_select);
	const BOOL nested_facts = std::string::npos != nested_artifact.find(
		"\"arity\":1,\"column_facts\":{\"used\":[" + outer_column +
		"],\"defined\":[],\"value_type\":\"0.16.1.0\",\"value_typmod\":-1}") &&
		std::string::npos != nested_artifact.find("\"output\":[" + outer_column + "],\"outer\":[]");
	// A free-reference set hides local reads after the enclosing row binds
	// them. The retained-scope footprint must still expose both identities.
	CColRefSet *frame = dslproperties::PcrsFrameReads(mp, outer_select);
	BOOL frame_facts = nullptr != frame && frame->Size() == 2 &&
		frame->FMember((*cols)[0]) && frame->FMember((*right_cols)[0]);
	CRefCount::SafeRelease(frame);
	frame = dslproperties::PcrsFrameReads(mp, get);
	frame_facts &= nullptr != frame && 0 == frame->Size();
	CRefCount::SafeRelease(frame);
	plain_select->AddRef();
	CExpression *bounded_select = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalMaxOneRow(mp), plain_select);
	frame = dslproperties::PcrsFrameReads(mp, bounded_select);
	CColRefSet *child_frame = dslproperties::PcrsFrameReads(mp, plain_select);
	frame_facts &= nullptr != frame && nullptr != child_frame &&
		frame->Equals(child_frame) && 0 < frame->Size();
	CRefCount::SafeRelease(frame);
	CRefCount::SafeRelease(child_frame);
	bounded_select->Release();
	for (BOOL cardinality : {false, true})
	{
		get->AddRef();
		CExpression *guard = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarAssertConstraintList(mp),
			GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarAssertConstraint(mp,
				GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("assertion"))),
				fixture.PexprEqPred((*cols)[0], (*cols)[0])));
		CExpression *assertion = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalAssert(mp, GPOS_NEW(mp) CException(CException::ExmaSQL,
				cardinality ? CException::ExmiSQLMaxOneRow : CException::ExmiSQLCheckConstraintViolation)),
			get, guard);
		frame = dslproperties::PcrsFrameReads(mp, assertion);
		frame_facts &= nullptr != frame && 1 == frame->Size() && frame->FMember((*cols)[0]) &&
			CDSLPlanTemplate::Serialize(mp, assertion).find(cardinality ?
				"\"assertion_sqlstate\":\"21000\"" : "\"assertion_sqlstate\":\"23514\"") != std::string::npos;
		CRefCount::SafeRelease(frame);
		assertion->Release();
	}
	CExpression *rank_assert = CXformUtils::PexprAssertOneRow(mp, get);
	const std::string rank_json = CDSLPlanTemplate::Serialize(mp, rank_assert);
	frame = dslproperties::PcrsFrameReads(mp, rank_assert);
	frame_facts &= nullptr != frame && frame->ContainsAll(get->DeriveOutputColumns()) &&
		rank_json.find("\"window_unpartitioned\":true,\"window_ordered\":false,\"window_framed\":false") != std::string::npos &&
		rank_json.find("\"window_distinct\":false,\"window_star\":false,\"window_simple_aggregate\":false,\"window_aggregate\":false") != std::string::npos;
	CRefCount::SafeRelease(frame);
	rank_assert->Release();
	CExpression *partitioned = CXformUtils::PexprWindowWithRowNumber(mp, get, cols);
	const std::string partition_json = CDSLPlanTemplate::Serialize(mp, partitioned);
	frame = dslproperties::PcrsFrameReads(mp, partitioned);
	frame_facts &= nullptr != frame && frame->ContainsAll(get->DeriveOutputColumns()) &&
		partition_json.find("\"window_unpartitioned\":false") != std::string::npos;
	CRefCount::SafeRelease(frame);
	partitioned->Release();
	for (BOOL anti : {false, true})
	{
		get->AddRef();
		right->AddRef();
		CExpression *predicate = CUtils::PexprScalarConstBool(mp, true);
		CExpression *join = anti
			? CUtils::PexprLogicalJoin<CLogicalLeftAntiSemiJoin>(mp, get, right, predicate)
			: CUtils::PexprLogicalJoin<CLogicalLeftSemiJoin>(mp, get, right, predicate);
		frame = dslproperties::PcrsFrameReads(mp, join);
		frame_facts &= nullptr != frame && frame->ContainsAll(get->DeriveOutputColumns()) &&
			frame->ContainsAll(right->DeriveOutputColumns());
		CRefCount::SafeRelease(frame);
		join->Release();
	}
	for (BOOL left_outer : {false, true})
	{
		get->AddRef();
		right->AddRef();
		CExpression *apply = left_outer
			? CUtils::PexprLogicalApply<CLogicalLeftOuterCorrelatedApply>(mp, get, right,
				(*right_cols)[0], COperator::EopScalarSubquery,
				fixture.PexprEqPred((*cols)[0], (*right_cols)[0]))
			: CUtils::PexprLogicalApply<CLogicalInnerCorrelatedApply>(mp, get, right,
				(*right_cols)[0], COperator::EopScalarSubquery,
				fixture.PexprEqPred((*cols)[0], (*right_cols)[0]));
		frame = dslproperties::PcrsFrameReads(mp, apply);
		frame_facts &= nullptr != frame && 2 == frame->Size() &&
			frame->FMember((*cols)[0]) && frame->FMember((*right_cols)[0]) &&
			CDSLPlanTemplate::Serialize(mp, apply).find("\"frame_reads\":null") == std::string::npos;
		CRefCount::SafeRelease(frame);
		apply->Release();
	}
	for (ULONG arity = 0; arity <= 2; ++arity)
	{
		CExpressionArray *arguments = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG i = 0; i < arity; ++i)
			arguments->Append(CUtils::PexprScalarIdent(mp, (*cols)[0]));
		// Existing synthetic immutable function metadata, not a claim of cast
		// safety: footprint capture is independent of its implementation.
		CExpression *cast = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarCast(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 23 /* int4 */),
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 100300), false), arguments);
		frame = dslproperties::PcrsFrameReads(mp, cast);
		frame_facts &= 1 == arity
			? nullptr != frame && 1 == frame->Size() && frame->FMember((*cols)[0])
			: nullptr == frame;
		if (1 == arity)
			frame_facts &= CDSLPlanTemplate::Serialize(mp, cast).find(
				"\"function_mdid\":\"0.100300.1.0\",\"binary_coercible\":false") != std::string::npos;
		CRefCount::SafeRelease(frame);
		cast->Release();
	}
	IMDId *coalesce_type = (*cols)[0]->RetrieveType()->MDId();
	coalesce_type->AddRef();
	CExpression *coalesce = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarCoalesce(mp, coalesce_type),
		CUtils::PexprScalarIdent(mp, (*cols)[0]), CUtils::PexprScalarIdent(mp, (*right_cols)[0]));
	frame = dslproperties::PcrsFrameReads(mp, coalesce);
	frame_facts &= nullptr != frame && 2 == frame->Size() &&
		frame->FMember((*cols)[0]) && frame->FMember((*right_cols)[0]);
	CRefCount::SafeRelease(frame);
	coalesce->Release();
	CExpression *clause = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSortGroupClause(mp, 0, 96, 97, false, true));
	frame = dslproperties::PcrsFrameReads(mp, clause);
	frame_facts &= nullptr != frame && 0 == frame->Size();
	CRefCount::SafeRelease(frame);
	clause->Release();
	CExpression *grouped = fixture.PexprLogicalGbAgg(right, right_cols,
		first, (*right_cols)[0]);
	binding_facts &= CDSLPlanTemplate::FSlice(mp, grouped, "r", {"r/0"},
		&binding_template, &binding_error, &bindings) &&
		bindings.find("\"kind\":\"f\",\"bound\":true,\"expressions\":[") != std::string::npos;
	CExpression *grouped_exists = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSubqueryExists(mp), grouped);
	frame = dslproperties::PcrsFrameReads(mp, grouped_exists);
	frame_facts &= grouped_exists->DeriveUsedColumns()->Size() == 0 &&
		nullptr != frame && frame->Size() == 1 && frame->FMember((*right_cols)[0]);
	CRefCount::SafeRelease(frame);
	frame_facts &= CDSLPlanTemplate::Serialize(mp, grouped).find(
		"\"frame_reads\":[" + local_column + ']') != std::string::npos;
	grouped->AddRef();
	CExpression *grouped_scalar = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSubquery(mp, first, false, false), grouped);
	frame = dslproperties::PcrsFrameReads(mp, grouped_scalar);
	frame_facts &= nullptr != frame && frame->Size() == 2 && frame->FMember(first) &&
		frame->FMember((*right_cols)[0]);
	CRefCount::SafeRelease(frame);
	// The chosen scalar column is not the first column of this two-output
	// query. Preserve it explicitly, including through a ProjectElement port.
	const std::string selected_column = "\"subquery_column\":" + column(first);
	frame_facts &= CDSLPlanTemplate::Serialize(mp, grouped_scalar).find(
		selected_column + ",\"generated_by_exists\":false,\"generated_by_quantified\":false") != std::string::npos;
	for (ULONG mode = 0; mode < 4; ++mode)
	{
		grouped->AddRef();
		CScalar *subquery = mode < 2 ? static_cast<CScalar *>(GPOS_NEW(mp)
			CScalarSubquery(mp, first, 0 == mode, 1 == mode)) :
			mode == 2 ? static_cast<CScalar *>(GPOS_NEW(mp) CScalarSubqueryAny(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 96),
				GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("=")), first)) :
			static_cast<CScalar *>(GPOS_NEW(mp) CScalarSubqueryAll(mp,
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 96),
				GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("=")), first));
		CExpression *value = mode < 2 ? GPOS_NEW(mp) CExpression(mp, subquery, grouped) :
			GPOS_NEW(mp) CExpression(mp, subquery, grouped, CUtils::PexprScalarIdent(mp, (*cols)[0]));
		if (mode >= 2)
		{
			frame = dslproperties::PcrsFrameReads(mp, value);
			frame_facts &= nullptr != frame && frame->Size() == 3 &&
				frame->FMember(first) && frame->FMember((*right_cols)[0]) &&
				frame->FMember((*cols)[0]);
			CRefCount::SafeRelease(frame);
		}
		get->AddRef();
		CExpression *wrapped = mode < 2 ? GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp),
			get, GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp),
				CUtils::PexprScalarProjectElement(mp, fixture.PcrCreateInt4("subquery"), value))) :
			CUtils::PexprLogicalSelect(mp, get, value);
		const std::string exported = CDSLPlanTemplate::Serialize(mp, wrapped);
		frame_facts &= exported.find(selected_column) != std::string::npos;
		if (mode < 2)
			frame_facts &= exported.find(std::string("\"generated_by_exists\":") +
				(0 == mode ? "true" : "false") + ",\"generated_by_quantified\":" +
				(1 == mode ? "true" : "false")) != std::string::npos;
		else
			frame_facts &= exported.find("\"operator_mdid\":\"0.96.1.0\"") != std::string::npos;
		wrapped->Release();
	}
	grouped_scalar->Release();
	grouped_exists->Release();
	for (ULONG shape = 0; shape < 7; ++shape)
	{
		plain_select->AddRef();
		CExpression *offset = 3 == shape ? CUtils::PexprScalarIdent(mp, (*cols)[0])
			: CUtils::PexprScalarConstInt8(mp, 1 == shape ? -1 : 6 == shape ? 2 : 0);
		CExpression *count = CUtils::PexprScalarConstInt8(mp, 4 == shape ? -1 : 1,
			2 == shape || 5 <= shape);
		CExpression *limit = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CLogicalLimit(mp, GPOS_NEW(mp) COrderSpec(mp), true,
				shape < 5, false), plain_select, offset, count);
		frame = dslproperties::PcrsFrameReads(mp, limit);
		const BOOL known = 0 == shape || 5 <= shape;
		frame_facts &= known ? nullptr != frame && frame->Size() == 1 && frame->FMember((*cols)[0])
			: nullptr == frame;
		CRefCount::SafeRelease(frame);
		limit->Release();
	}
	// A partition key outside the child remains unknown inside EXISTS and AND.
	CExpression *unknown = CXformUtils::PexprWindowWithRowNumber(mp, right, cols);
	frame = dslproperties::PcrsFrameReads(mp, unknown);
	frame_facts &= nullptr == frame &&
		CDSLPlanTemplate::Serialize(mp, unknown).find("\"frame_reads\":null") != std::string::npos;
	CRefCount::SafeRelease(frame);
	binding_facts &= CDSLPlanTemplate::FSlice(mp, unknown, "r", {"r"},
		&binding_template, &binding_error, &bindings) &&
		bindings.find("\"frame_reads\":null") != std::string::npos;
	// The coarse dedup view uses the same snapshot path without inline bindings.
	binding_facts &= CDSLPlanTemplate::FSlice(mp, dedup, "r", {"r/0"},
		&binding_template, &binding_error, &bindings) &&
		bindings.find("\"symbol\":\"s0\",\"kind\":\"s\",\"bound\":true,\"columns\":[" +
			outer_column + ']') != std::string::npos;
	CWStringDynamic binding_request_errors(mp);
	for (BOOL enabled : {false, true})
	{
		const std::string config = "experiment: bindings\ntemplate_root: r\n"
			"template_cuts: [r/0]\ntemplate_bindings: " + std::string(enabled ? "true" : "false") +
			(enabled ? "" : "\ntrace_rule_edges: false") + "\ncardinalities:\n";
		CDSLStatsExperimentSnapshot *bound_request = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp, config.c_str(), plain_select, &binding_request_errors);
		binding_facts &= nullptr != bound_request && bound_request->FTraceRuleEdges() == enabled &&
			(bound_request->TemplateSelectionArtifact(plain_select).find("source_bindings") !=
				std::string::npos) == enabled;
		GPOS_DELETE(bound_request);
	}
	CExpression *unknown_exists = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarSubqueryExists(mp), unknown);
	CExpression *junction = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarBoolOp(mp, CScalarBoolOp::EboolopAnd),
		CUtils::PexprScalarConstBool(mp, false), unknown_exists);
	frame = dslproperties::PcrsFrameReads(mp, junction);
	frame_facts &= nullptr == frame &&
		dslproperties::PcrsFrameReads(mp, nullptr) == nullptr;
	CRefCount::SafeRelease(frame);
	junction->Release();
	outer_select->Release();
	correlated_exists->Release();
	project->Release();
	const BOOL valid = std::string::npos != artifact.find(
		"\"schema\":\"pgorca.dsl.plan-template.v1\"") &&
		std::string::npos != artifact.find(
			"\"path\":\"r\",\"orca_operator\":\"CLogicalSelect\"") &&
		std::string::npos != artifact.find("\"Exists\"") &&
		std::string::npos != artifact.find(
			"\"relational_children\":[\"r/0\",\"r/1\"]") &&
		std::string::npos != artifact.find(
			"\"path\":\"r/0\",\"orca_operator\":\"CLogicalGet\"") &&
		std::string::npos != artifact.find(
			"\"dsl_views\":[\"Input\"],\"requires_cut\":false") &&
		std::string::npos != artifact.find(
			"\"path\":\"r/1\",\"orca_operator\":\"CLogicalGet\"") &&
		std::string::npos != artifact.find("\"tree\":[{\"path\":\"s1\"") &&
		std::string::npos != artifact.find("\"operator_text\":\"CScalarSubqueryExists\"") &&
		std::string::npos != artifact.find("\"complete\":true}") &&
		std::string::npos != query_context.find("\"plan_template\":" + artifact) &&
		std::string::npos == candidate_context.find("\"plan_template\"") &&
		column_facts && nested_facts && frame_facts && binding_facts &&
		selection_valid && selection_error.empty() && exists_sliced &&
		exists_slice == "Exists(Input<t0>,Input<t1>)" &&
		exists_error.empty() &&
		!CDSLPlanTemplate::FValidateSelection(
			select, "r/0", {"r/1"}, &selection_error) &&
		selection_error == "cut path is outside selected root: r/1" &&
		!CDSLPlanTemplate::FValidateSelection(
			select, "r", {"r/0", "r/0"}, &selection_error) &&
		selection_error == "duplicate cut path: r/0" && sliced_ok &&
		sliced == "Filter<ValueBool(Call(h0,Args(Column(a2),Args(n0,Args())))) a0>(Input<t0>)" && slice_error.empty() &&
		join_sliced &&
		join_slice == "InnerJoin<ValueBool(Call(h0,Args(Column(a2),Args(Column(a3),Args())))) a0 a1>(Input<t0>,Input<t1>)" &&
		join_error.empty() &&
		dedup_sliced && dedup_slice == "Proj*<a0 s0>(Input<t0>)" &&
		dedup_error.empty() &&
		nullptr != request && request->FHasTemplateSelection() &&
		requested_slice ==
			"{\"schema\":\"pgorca.dsl.plan-slice.v1\",\"root_path\":\"r\","
			"\"cut_paths\":[\"r/0\"],\"status\":\"ok\","
			"\"source_template\":\"Filter<ValueBool(Call(h0,Args(Column(a2),Args(n0,Args())))) a0>(Input<t0>)\",\"error\":null}" &&
		!CDSLPlanTemplate::FValidateSelection(
			nested_select, "r", {"r/0", "r/0/0"}, &selection_error) &&
		selection_error == "cut paths must form an antichain";
	GPOS_DELETE(request);
	dedup->Release();
	join->Release();
	join_predicate->Release();
	right->Release();
	nested_select->Release();
	outer_predicate->Release();
	plain_select->Release();
	predicate->Release();
	select->Release();
	exists->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_RehashAlreadyEquivalentGroups()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	// Four bag-equivalent VALUES orders, partitioned between two parent groups.
	// Try every partition so the test does not depend on hash bucket traversal.
	for (ULONG dsl = 0; dsl < 2; ++dsl)
	{
		for (ULONG pair = 1; pair < 4; ++pair)
		{
			CDSLTestFixture fixture(mp);
			CAutoTraceFlag trace(EopttracePrintDSLRule, dsl != 0);
			COptCtxt *context = COptCtxt::PoctxtFromTLS();
			const CHAR *identity = "Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|"
				"TableEq(t1,t0);AttrsEq(a1,a0);PredicateEq(p1,p0)";
			CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp, identity, "EQ", nullptr);
			CDSLRule *alias = CDSLRuleParser::PdslruleParse(mp, identity, "EQ", nullptr);
			GPOS_UNITTEST_ASSERT(nullptr != rule && nullptr != alias);
			CMemo memo(mp);
			const auto insert = [&](CExpression *expr, CGroup *owner, CGroupArray *children,
				CGroupExpression **result = nullptr)
			{
				CGroupExpression *origin = nullptr;
				if (dsl && children->Size() > 0)
				{
					CGroupProxy child((*children)[0]);
					origin = child.PgexprFirst();
				}
				expr->Pop()->AddRef();
				CGroupExpression *gexpr = GPOS_NEW(mp) CGroupExpression(mp,
					expr->Pop(), children, nullptr != origin ? CXform::ExfDSLRuleSelect : CXform::ExfInvalid,
					origin, false);
				CGroupExpression *canonical = nullptr;
				CGroup *group = memo.PgroupInsert(owner, expr, gexpr, &canonical);
				GPOS_UNITTEST_ASSERT(nullptr != gexpr->Pgroup());
				GPOS_UNITTEST_ASSERT(canonical == gexpr);
				const ULONG size = memo.UlGrpExprs();
				expr->Pop()->AddRef();
				children->AddRef();
				CGroupExpression *duplicate = GPOS_NEW(mp) CGroupExpression(mp,
					expr->Pop(), children, CXform::ExfInvalid, nullptr, false);
				CGroup *same = memo.PgroupInsert(group, expr, duplicate, &canonical);
				GPOS_UNITTEST_ASSERT(same == group && canonical == gexpr &&
					nullptr == duplicate->Pgroup() && size == memo.UlGrpExprs());
				duplicate->Release();
				if (nullptr != result)
					*result = gexpr;
				return group;
			};
			CExpression *predicate = CUtils::PexprScalarConstBool(mp, true);
			CGroup *scalar = insert(predicate, nullptr, GPOS_NEW(mp) CGroupArray(mp));
			CColRefArray *columns = GPOS_NEW(mp) CColRefArray(mp);
			columns->Append(fixture.PcrCreateInt4("v"));
			CExpression *inputs[4];
			CGroup *leaves[4];
			for (ULONG i = 0; i < 4; ++i)
			{
				IDatum2dArray *rows = GPOS_NEW(mp) IDatum2dArray(mp);
				for (ULONG j = 0; j < 4; ++j)
				{
					CExpression *value = CUtils::PexprScalarConstInt4(mp, (i + j) % 4);
					IDatum *datum = CScalarConst::PopConvert(value->Pop())->GetDatum();
					datum->AddRef();
					IDatumArray *row = GPOS_NEW(mp) IDatumArray(mp);
					row->Append(datum);
					rows->Append(row);
					value->Release();
				}
				columns->AddRef();
				inputs[i] = GPOS_NEW(mp) CExpression(mp,
					GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, rows));
				leaves[i] = insert(inputs[i], nullptr, GPOS_NEW(mp) CGroupArray(mp));
			}
			CGroup *parents[2] = {nullptr, nullptr};
			for (ULONG i = 0; i < 4; ++i)
			{
				const ULONG owner = (i == 0 || i == pair) ? 0 : 1;
				CExpression *filter = fixture.PexprLogicalSelect(inputs[i], predicate);
				CGroupArray *children = GPOS_NEW(mp) CGroupArray(mp);
				children->Append(leaves[i]);
				children->Append(scalar);
				CGroupExpression *parentExpr = nullptr;
				parents[owner] = insert(filter, parents[owner], children, &parentExpr);
				const std::string path = "r/" + std::to_string(i);
				context->RegisterDSLGroupExpressionOrigin(parentExpr, rule,
					path.c_str(), "memo_consumes", "memo_inserted", i + 1);
				context->RegisterDSLGroupExpressionOrigin(parentExpr, alias,
					path.c_str(), "memo_consumes", "memo_inserted", i + 1);
				GPOS_UNITTEST_ASSERT(context->DSLGroupExpressionOrigins(parentExpr)->size() == 1);
				// Same rule/path, different producing attempt: retain both only
				// while tracing. Canonical rule aliases of one attempt still dedup.
				context->RegisterDSLGroupExpressionOrigin(parentExpr, alias,
					path.c_str(), "memo_consumes", "memo_inserted", i + 5);
				GPOS_UNITTEST_ASSERT(context->DSLGroupExpressionOrigins(parentExpr)->size() == (dsl ? 2 : 1));
				filter->Release();
			}
			for (ULONG i = 0; i < memo.UlpGroups(); ++i)
			{
				CGroup *group = memo.Pgroup(i);
				CGroupProxy proxy(group);
				proxy.SetState(CGroup::estExploring);
				proxy.SetState(CGroup::estExplored);
				for (CGroupExpression *expr = proxy.PgexprFirst(); nullptr != expr;
					 expr = proxy.PgexprNext(expr))
				{
					expr->SetState(CGroupExpression::estExploring);
					expr->SetState(CGroupExpression::estExplored);
				}
			}
			memo.SetRoot(parents[0]);
			for (ULONG i = 0; i < 3; ++i)
				CMemo::MarkDuplicates(leaves[i], leaves[3]);
			memo.GroupMerge();
			BOOL valid = CGroup::FDuplicateGroups(parents[0], parents[1]) &&
				memo.PgroupRoot()->UlGExprs() == 1 && leaves[3]->UlGExprs() == 4 &&
				!CGroup::FReachable(mp, leaves[3], memo.PgroupRoot());
			const ULONG count = memo.UlGrpExprs();
			CGroupProxy root(memo.PgroupRoot());
			const auto *origins = context->DSLGroupExpressionOrigins(root.PgexprFirst());
			ULONG inserted = 0;
			ULONG inherited = 0;
			ULONG producers = 0;
			if (nullptr != origins)
				for (const auto &origin : *origins)
				{
					inserted += origin.m_outcome == "memo_inserted";
					inherited += origin.m_outcome == "memo_rehashed";
					if (dsl)
					{
						valid = valid && origin.m_candidate_sequence >= 1 && origin.m_candidate_sequence <= 8;
						if (origin.m_candidate_sequence >= 1 && origin.m_candidate_sequence <= 8)
							producers |= 1UL << (origin.m_candidate_sequence - 1);
					}
				}
			valid = valid && inserted == (dsl ? 2 : 1) && inherited == (dsl ? 6 : 0) &&
				(!dsl || producers == 255);
			const auto originCount = nullptr == origins ? 0 : origins->size();
			memo.GroupMerge();
			valid = valid && memo.UlGrpExprs() == count && nullptr != origins &&
				origins->size() == originCount;
			for (CExpression *input : inputs)
				input->Release();
			predicate->Release();
			columns->Release();
			alias->Release();
			rule->Release();
			if (!valid)
				return GPOS_FAILED;
		}
	}
	return GPOS_OK;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_ShapesAndBindings()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *get = fixture.PexprLogicalGet("private_name", 1, &cols);
	CExpression *pred = fixture.PexprEqConst((*cols)[0], 7);
	CExpression *other = fixture.PexprEqConst((*cols)[0], 999);
	CExpression *select = fixture.PexprLogicalSelect(get, pred);
	const std::string shape = CDSLStatsExperimentSnapshot::ExpressionShape(select);
	BOOL valid = nullptr == select->Pstats() && nullptr == get->Pstats() &&
		std::string::npos == shape.find("private_name") &&
		std::string::npos != shape.find("\"CScalarCmp\":1") &&
		std::string::npos != shape.find("\"depth\":3") &&
		CDSLStatsExperimentSnapshot::ExpressionShape(pred) ==
			CDSLStatsExperimentSnapshot::ExpressionShape(other);
	const std::string select_route = CDSLStatsExperimentSnapshot::RouteContext(select);
	valid = valid && std::string::npos != select_route.find(
		"\"relational_tree\":{\"encoding\":\"preorder_operator_arity\","
		"\"nodes\":\"CLogicalSelect/1 CLogicalGet/0\",\"complete\":true}");
	CExpression *inner = fixture.PexprLogicalGet("private_inner", 1);
	CExpression *exists = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarSubqueryExists(mp), inner);
	CExpression *exists_select = fixture.PexprLogicalSelect(get, exists);
	valid = valid && std::string::npos !=
		CDSLStatsExperimentSnapshot::RouteContext(exists_select).find(
			"\"nodes\":\"CLogicalSelect/2 CLogicalGet/0 CLogicalGet/0\"");
	exists_select->Release();
	exists->Release();
	CExpression *pattern = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternLeaf(mp));
	valid = valid && std::string::npos !=
		CDSLStatsExperimentSnapshot::ExpressionShape(pattern).find("\"pattern_nodes\":1");
	pattern->Release();
	CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
	CColRef2dArray *inputCols = GPOS_NEW(mp) CColRef2dArray(mp);
	for (ULONG i = 0; i < 4100; ++i)
	{
		get->AddRef();
		children->Append(get);
		cols->AddRef();
		inputCols->Append(cols);
	}
	cols->AddRef();
	CExpression *wide = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalUnionAll(mp, cols, inputCols), children);
	const std::string partial = CDSLStatsExperimentSnapshot::ExpressionShape(wide);
	valid = valid && std::string::npos != partial.find("\"complete\":false") &&
		std::string::npos != partial.find("\"nodes\":4096");
	const std::string wide_context = CDSLStatsExperimentSnapshot::InputContext(wide);
	valid = valid && wide_context.size() >= 19 &&
		wide_context.substr(wide_context.size() - 19) == "],\"complete\":true}}";
	const size_t tree_begin = wide_context.find("\"source_tree\":");
	ULONG observed_gets = 0;
	for (size_t pos = wide_context.find("CLogicalGet", tree_begin);
		pos != std::string::npos; pos = wide_context.find("CLogicalGet", pos + 1))
		++observed_gets;
	valid = valid && observed_gets == 4100 && nullptr == wide->Pstats() && nullptr == get->Pstats();
	const std::string route_context = CDSLStatsExperimentSnapshot::RouteContext(wide);
	valid = valid && std::string::npos != route_context.find("\"encoding\":\"preorder_operator_arity\"") &&
		std::string::npos == route_context.find("logical_properties") &&
		std::string::npos == route_context.find("relation_oid");
	observed_gets = 0;
	for (size_t pos = route_context.find("CLogicalGet"); pos != std::string::npos;
		 pos = route_context.find("CLogicalGet", pos + 1))
		++observed_gets;
	valid = valid && observed_gets == 8200;
	const auto records = CDSLStatsExperimentSnapshot::ContextRecords(7, "input_context", wide_context);
	std::string restored;
	for (size_t i = 0; i < records.size(); ++i)
	{
		const std::string &record = records[i];
		valid = valid && record.size() < 8192 && std::string::npos !=
			record.find("\"part\":" + std::to_string(i) + ",\"parts\":" + std::to_string(records.size()));
		const size_t begin = record.find("\"fragment\":\"") + 12;
		const size_t end = record.find('"', begin);
		for (size_t pos = begin; pos < end; pos += 2)
			restored.push_back(static_cast<CHAR>(std::strtoul(record.substr(pos, 2).c_str(), nullptr, 16)));
	}
	valid = valid && records.size() > 1 && restored == wide_context;
	const std::string small = "{\"empty\":true}";
	const auto direct = CDSLStatsExperimentSnapshot::ContextRecords(8, "binding_context", small);
	valid = valid && direct.size() == 1 && std::string::npos != direct[0].find("\"value\":" + small);
	const auto route = CDSLStatsExperimentSnapshot::ContextRecords(9, "route_input_context", small);
	valid = valid && route.size() == 1 && std::string::npos !=
		route[0].find("\"field\":\"route_input_context\"");
	wide->Release();
	pred->Pop()->AddRef();
	(*pred)[0]->AddRef();
	(*pred)[1]->AddRef();
	CExpression *reversed = GPOS_NEW(mp) CExpression(mp, pred->Pop(), (*pred)[1], (*pred)[0]);
	valid = valid && CDSLStatsExperimentSnapshot::ExpressionShape(pred) ==
		CDSLStatsExperimentSnapshot::ExpressionShape(reversed) &&
		CDSLStatsExperimentSnapshot::InputContext(pred) !=
		CDSLStatsExperimentSnapshot::InputContext(reversed) && nullptr == pred->Pstats();
	reversed->Release();
	CWStringDynamic errors(mp);
	CDSLRule *rule = CDSLRuleParser::PdslruleParse(mp,
		"Filter<p0 a0>(Input<t0>)|Input<t1>|TableEq(t1,t0)", "EQ", &errors);
	if (nullptr != rule)
	{
		CDSLModel *model = GPOS_NEW(mp) CDSLModel(mp);
		const std::string empty = CDSLStatsExperimentSnapshot::BindingContext(rule, model);
		valid = valid && std::string::npos != empty.find("\"bound\":false") &&
			std::string::npos != empty.find("\"total_symbols\":2");
		for (ULONG i = 0; i < rule->PfragSrc()->Pdrgpsym()->Size(); ++i)
		{
			const CDSLSymbol *sym = (*rule->PfragSrc()->Pdrgpsym())[i];
			if (EdslsymTable == sym->Esymkind())
				valid = model->FBind(sym, select) && valid;
			else if (EdslsymPred == sym->Esymkind())
				valid = model->FBind(sym, pred) && valid;
		}
		const std::string bound = CDSLStatsExperimentSnapshot::BindingContext(rule, model);
		valid = valid && std::string::npos != bound.find("after_evaluation") &&
			std::string::npos == bound.find("\"bound\":false") &&
			std::string::npos != bound.find("\"CLogicalSelect\":1") &&
			std::string::npos != bound.find("\"memo_group\":null") &&
			std::string::npos != bound.find("\"stats_source\":\"missing\",\"rows\":null") &&
			std::string::npos != bound.find("\"omitted_symbols\":0") && nullptr == select->Pstats();
		model->Release();
		rule->Release();
	}
	else
		valid = false;
	select->Release();
	other->Release();
	pred->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_InputContextDoesNotDeriveStats()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *get = fixture.PexprLogicalGet("first", 1, &cols);
	CTableDescriptor *table = CLogicalGet::PopConvert(get->Pop())->Ptabdesc();
	table->AddRef();
	CExpression *other = fixture.PexprLogicalGet(table, "renamed");
	const std::string context = CDSLStatsExperimentSnapshot::InputContext(get);
	BOOL valid = nullptr == get->Pstats() &&
		context == CDSLStatsExperimentSnapshot::InputContext(other) &&
		std::string::npos != context.find("\"rows\":null") &&
		std::string::npos != context.find("\"memo_state\":null") &&
		std::string::npos != context.find("\"source_tree\":{\"request_binding\":null,\"nodes\":[{\"operator\":\"CLogicalGet\",\"arity\":0,\"relation_oid\":") &&
		std::string::npos != context.find("\"request_index\":null") &&
		std::string::npos == context.find("\"relation_oid\":null") &&
		std::string::npos != context.find("\"stats_source\":\"missing\"");
	const std::string keyed = CDSLStatsExperimentSnapshot::InputContext(get, mp);
	const std::string query_input = CDSLStatsExperimentSnapshot::InputContext(get, mp, true);
	valid = valid && std::string::npos != query_input.find("\"capture\":\"before_memo_initialization\"") &&
		std::string::npos != query_input.find("\"scope\":\"query_after_preprocessing\"") &&
		std::string::npos != query_input.find("\"rows\":null") && nullptr == get->Pstats();
	const auto query_records = CDSLStatsExperimentSnapshot::ContextRecords(1, "query_input_context", query_input);
	valid = valid && !query_records.empty() &&
		std::string::npos != query_records[0].find("\"field\":\"query_input_context\"");
	valid = valid && nullptr == get->Pstats() &&
		std::string::npos != keyed.find("\"reference_key\":\"" +
			CDSLStatsExperimentSnapshot::Fingerprint(mp, get) + "\"") &&
		keyed != CDSLStatsExperimentSnapshot::InputContext(other, mp);
	// Table IDs/attribute numbers are declaration metadata, not derived stats.
	// Slots preserve repeated references and distinguish aliases without names.
	CColRef *base = (*cols)[0];
	CColRef *alias = (*CLogicalGet::PopConvert(other->Pop())->PdrgpcrOutput())[0];
	base->SetMdidTable(table->MDId());
	alias->SetMdidTable(table->MDId());
	CExpression *same_column = fixture.PexprEqPred(base, base);
	CExpression *self_join = fixture.PexprEqPred(base, alias);
	CExpression *computed_column = fixture.PexprEqPred(base, fixture.PcrCreateInt4("computed"));
	const std::string same_context = CDSLStatsExperimentSnapshot::InputContext(same_column);
	const std::string alias_context = CDSLStatsExperimentSnapshot::InputContext(self_join);
	const std::string computed_context = CDSLStatsExperimentSnapshot::InputContext(computed_column);
	CExpression *not_equal = CUtils::PexprScalarCmp(mp, base, alias, IMDType::EcmptNEq);
	const std::string neq_context = CDSLStatsExperimentSnapshot::InputContext(not_equal);
	valid = valid && CDSLStatsExperimentSnapshot::ExpressionShape(self_join) ==
		CDSLStatsExperimentSnapshot::ExpressionShape(not_equal) && alias_context != neq_context &&
		std::string::npos != neq_context.find("\"scalar_kind\":\"neq\"") &&
		nullptr == not_equal->Pstats();
	not_equal->Release();
	const CHAR *test_kinds[] = {"is_true", "is_not_true", "is_false", "is_not_false",
		"is_unknown", "is_not_unknown"};
	for (ULONG i = 0; i < CScalarBooleanTest::EbtSentinel; ++i)
	{
		self_join->AddRef();
		CExpression *test = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBooleanTest(mp, static_cast<CScalarBooleanTest::EBoolTest>(i)), self_join);
		const std::string observed = CDSLStatsExperimentSnapshot::InputContext(test);
		valid = valid && std::string::npos != observed.find(
			std::string("\"scalar_kind\":\"") + test_kinds[i] + "\"") && nullptr == test->Pstats();
		valid &= std::string::npos != CDSLPlanTemplate::Serialize(mp, test).find(
			std::string("\"scalar_kind\":\"") + test_kinds[i] + "\"");
		test->Release();
	}
	CExpression *joined = fixture.PexprLogicalInnerJoin(get, other, self_join);
	CExpression *projected = fixture.PexprLogicalProject(get, cols);
	const std::string joined_context = CDSLStatsExperimentSnapshot::InputContext(joined);
	const std::string projected_context = CDSLStatsExperimentSnapshot::InputContext(projected);
	valid = valid && std::string::npos != joined_context.find("\"referenced_output_slots\":[0]") &&
		std::string::npos != joined_context.find("\"referenced_output_slots\":[1]") &&
		std::string::npos != projected_context.find("\"referenced_definition_slot\":0") &&
		nullptr == joined->Pstats() && nullptr == projected->Pstats();
	joined->Release();
	projected->Release();
	valid = valid && std::string::npos != same_context.find("\"column_ref\":{\"slot\":0,\"kind\":\"table\",\"attribute_number\":1") &&
		std::string::npos == same_context.find("\"slot\":1") &&
		std::string::npos != alias_context.find("\"column_ref\":{\"slot\":1,\"kind\":\"table\"") &&
		std::string::npos != computed_context.find("\"column_ref\":{\"slot\":1,\"kind\":\"computed\",\"attribute_number\":null,\"relation_oid\":null}") &&
		nullptr == same_column->Pstats() && nullptr == self_join->Pstats() && nullptr == computed_column->Pstats();
	same_column->Release();
	self_join->Release();
	computed_column->Release();
	CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
	CColRef2dArray *input_cols = GPOS_NEW(mp) CColRef2dArray(mp);
	for (ULONG i = 0; i < 9; ++i)
	{
		get->AddRef();
		children->Append(get);
		cols->AddRef();
		input_cols->Append(cols);
	}
	cols->AddRef();
	CExpression *join = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalUnionAll(mp, cols, input_cols), children);
	const std::string wide = CDSLStatsExperimentSnapshot::InputContext(join);
	valid = valid && nullptr == join->Pstats() && nullptr == get->Pstats() &&
		std::string::npos != wide.find("\"relational_children\":9") &&
		std::string::npos != wide.find("\"omitted_children\":1");
	CGroup *group = GPOS_NEW(mp) CGroup(mp, false);
	{
		CGroupProxy proxy(group);
		proxy.SetId(0);
		proxy.InitProperties(GPOS_NEW(mp) CDrvdPropRelational(mp));
		get->Pop()->AddRef();
		CGroupExpression *gexpr = GPOS_NEW(mp) CGroupExpression(mp, get->Pop(),
			GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr, false);
		proxy.Insert(gexpr);
		get->Pop()->AddRef();
		CExpression *bound = GPOS_NEW(mp) CExpression(mp, get->Pop(), gexpr);
		ULongPtrArray *ids = GPOS_NEW(mp) ULongPtrArray(mp);
		proxy.InitStats(gpnaucrates::CStatistics::MakeDummyStats(mp, ids, CDouble(42.0)));
		ids->Release();
		const std::string cached = CDSLStatsExperimentSnapshot::InputContext(bound);
		valid = valid && nullptr == bound->Pstats() && group->Pstats()->Rows() == CDouble(42.0) &&
			std::string::npos != cached.find("\"memo_group_expressions\":1") &&
			std::string::npos != cached.find("\"group_explored\":false") &&
			std::string::npos != cached.find("\"expression_implemented\":false") &&
			std::string::npos != cached.find("\"logical_properties\":null") &&
			std::string::npos != cached.find("\"stats_source\":\"memo_group\"") &&
			std::string::npos != cached.find("\"rows\":42");
		bound->Release();
		get->Pop()->AddRef();
		bound = GPOS_NEW(mp) CExpression(mp, get->Pop(), gexpr);
		const std::string direct = CDSLStatsExperimentSnapshot::InputContext(bound);
		valid = valid && nullptr != bound->Pstats() &&
			std::string::npos != direct.find("\"stats_source\":\"expression\"") &&
			std::string::npos != direct.find("\"rows\":42");
		bound->Release();
	}
	(void) group->FResetStats();
	valid = valid && nullptr == group->Pstats() &&
		0 == COptCtxt::PoctxtFromTLS()->UlDSLStatsLifecycleEvents();
	group->Release();
	join->Release();
	other->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_ConstantInputContext()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	auto check = [mp](CExpression *expr, const CHAR *expected, BOOL has_catalog_type = true) {
		const std::string context = CDSLStatsExperimentSnapshot::InputContext(expr);
		std::ostringstream fields;
		CDSLPlanTemplate::AppendScalarContext(fields, expr->Pop());
		// The shared trace exporter observes stored values without deriving
		// properties. The detached plan exporter must preserve those exact fields.
		const BOOL untouched = nullptr == expr->Pstats();
		// The deliberately opaque float8 fixture has no catalog entry. Its
		// stored payload is checked above, not passed to property derivation.
		const std::string plan = has_catalog_type ? CDSLPlanTemplate::Serialize(mp, expr) : "";
		const BOOL valid = untouched && std::string::npos != context.find(expected) &&
			std::string::npos != fields.str().find(expected) && (!has_catalog_type ||
			(std::string::npos != plan.find(expected) &&
			 std::string::npos != plan.find("\"value_type\":"))) && nullptr == expr->Pstats();
		if (!valid)
			GPOS_TRACE_FORMAT("Unexpected constant export (expected %s): %s", expected, plan.c_str());
		expr->Release();
		return valid;
	};
	BOOL valid = check(CUtils::PexprScalarConstInt4(mp, -7),
		"\"constant\":{\"kind\":\"int4\",\"is_null\":false,\"value_observed\":true,\"value\":-7}");
	valid &= check(CUtils::PexprScalarConstInt4(mp, 0), "\"value_observed\":true,\"value\":0}");
	for (auto mode : {CScalarArrayCmp::EarrcmpAny, CScalarArrayCmp::EarrcmpAll})
	{
		auto *items = GPOS_NEW(mp) CScalarConstArray(mp);
		for (BOOL is_null : {false, true})
			items->Append(GPOS_NEW(mp) CScalarConst(mp, GPOS_NEW(mp) CDatumInt4GPDB(
				GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 23), 7, is_null)));
		auto *array = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarArray(mp,
			GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 23),
			GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 1007), false, items));
		auto *cmp = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarArrayCmp(mp,
			GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 96),
			GPOS_NEW(mp) CWStringConst(GPOS_WSZ_LIT("=")), mode), CUtils::PexprScalarConstInt4(mp, 1), array);
		BOOL complete = false;
		const auto plan = CDSLPlanTemplate::Serialize(mp, cmp, &complete);
		const auto elements = plan.find("\"array_element_type\":\"0.23.1.0\",\"array_elements\":[");
		const auto first = plan.find("\"value_observed\":true,\"value\":7}", elements);
		valid &= complete && plan.find(CScalarArrayCmp::EarrcmpAny == mode ?
			"\"array_quantifier\":\"any\"" : "\"array_quantifier\":\"all\"") != std::string::npos &&
			plan.find("\"value_observed\":true,\"value\":null}", first) != std::string::npos;
		cmp->Release();
	}
	valid &= check(CUtils::PexprScalarConstInt8(mp, std::numeric_limits<LINT>::min()),
		"\"kind\":\"int8\",\"is_null\":false,\"value_observed\":true,\"value\":-9223372036854775808}");
	valid &= check(CUtils::PexprScalarConstInt8(mp, std::numeric_limits<LINT>::max()),
		"\"value_observed\":true,\"value\":9223372036854775807}");
	valid &= check(CUtils::PexprScalarConstBool(mp, false),
		"\"kind\":\"bool\",\"is_null\":false,\"value_observed\":true,\"value\":false}");
	valid &= check(CUtils::PexprScalarConstBool(mp, true), "\"value_observed\":true,\"value\":true}");
	valid &= check(CUtils::PexprScalarConstBool(mp, false, true),
		"\"kind\":\"bool\",\"is_null\":true,\"value_observed\":true,\"value\":null}");
	valid &= check(CUtils::PexprScalarConstOid(mp, std::numeric_limits<OID>::max()),
		"\"kind\":\"oid\",\"is_null\":false,\"value_observed\":true,\"value\":4294967295}");
	valid &= check(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarConst(mp,
		GPOS_NEW(mp) CDatumInt2GPDB(GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, GPDB_INT2_OID), -32768))),
		"\"kind\":\"int2\",\"is_null\":false,\"value_observed\":true,\"value\":-32768}");
	const double opaque = 1.25;
	for (BOOL is_null : {false, true})
	{
		CExpression *generic = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarConst(mp,
			GPOS_NEW(mp) CDatumGenericGPDB(mp, GPOS_NEW(mp) CMDIdGPDB(IMDId::EmdidGeneral, 701),
				default_type_modifier, &opaque, sizeof(opaque), is_null, 999, CDouble(999.0))));
		valid &= check(generic, is_null
			? "\"kind\":\"generic\",\"is_null\":true,\"value_observed\":true,\"value\":null}"
			: "\"kind\":\"generic\",\"is_null\":false,\"value_observed\":false,\"value\":null}", false);
	}
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_SetOpInputContext()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *left_cols = nullptr, *right_cols = nullptr;
	CExpression *left = fixture.PexprLogicalGet("left", 2, &left_cols);
	CExpression *right = fixture.PexprLogicalGet("right", 2, &right_cols);
	CColRefArray *reversed = GPOS_NEW(mp) CColRefArray(mp);
	reversed->Append((*right_cols)[1]);
	reversed->Append((*right_cols)[0]);
	CColRef2dArray *inputs = GPOS_NEW(mp) CColRef2dArray(mp);
	left_cols->AddRef();
	inputs->Append(left_cols);
	inputs->Append(reversed);
	CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
	children->Append(left);
	children->Append(right);
	left_cols->AddRef();
	CExpression *setop = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalUnionAll(mp, left_cols, inputs), children);
	const std::string context = CDSLStatsExperimentSnapshot::InputContext(setop);
	BOOL valid = std::string::npos != context.find(
		"\"setop_columns\":{\"output_slots\":[0,1],\"input_slots\":[[0,1],[2,3]]}") &&
		std::string::npos != context.find("\"referenced_output_slots\":[3,2]") &&
		std::string::npos != context.find("\"additional_column_refs\":[{\"slot\":0") &&
		std::string::npos == context.find("\"column_ref\":");
	// Scalar references keep their original numbering; only non-scalar ports
	// are appended, including the unreferenced column of the second input.
	CExpression *predicate = fixture.PexprEqConst((*left_cols)[1], 7);
	CExpression *select = fixture.PexprLogicalSelect(setop, predicate);
	const std::string selected = CDSLStatsExperimentSnapshot::InputContext(select);
	valid &= std::string::npos != selected.find(
		"\"setop_columns\":{\"output_slots\":[1,0],\"input_slots\":[[1,0],[2,3]]}") &&
		std::string::npos != selected.find("\"additional_column_refs\":[{\"slot\":1") &&
		nullptr == setop->Pstats() && nullptr == select->Pstats() &&
		nullptr == left->Pstats() && nullptr == right->Pstats();
	select->Release();
	predicate->Release();
	setop->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_CachedLogicalContext()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *columns = nullptr;
	CExpression *table = fixture.PexprLogicalGet("cached", 2, &columns);
	columns->AddRef();
	CExpression *get = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CLogicalConstTableGet(mp, columns, GPOS_NEW(mp) IDatum2dArray(mp)));
	table->Release();
	// Explicit fixture preparation, not a side effect of observation.
	CDrvdProp *props = get->PdpDerive();
	props->AddRef();
	CGroup *group = GPOS_NEW(mp) CGroup(mp, false);
	BOOL valid;
	{
		CGroupProxy proxy(group);
		proxy.SetId(0);
		proxy.InitProperties(props);
		get->Pop()->AddRef();
		CGroupExpression *gexpr = GPOS_NEW(mp) CGroupExpression(mp, get->Pop(),
			GPOS_NEW(mp) CGroupArray(mp), CXform::ExfInvalid, nullptr, false);
		proxy.Insert(gexpr);
		get->Pop()->AddRef();
		CExpression *bound = GPOS_NEW(mp) CExpression(mp, get->Pop(), gexpr);
		const std::string context = CDSLStatsExperimentSnapshot::InputContext(bound);
		valid = nullptr == bound->Pstats() && nullptr == group->Pstats() &&
			group->Pdp() == props && group->UlGExprs() == 1 &&
			std::string::npos != context.find("\"output_columns\":2") &&
			std::string::npos != context.find("\"outer_columns\":0") &&
			std::string::npos != context.find("\"source\":\"complete_memo_group\"");
		bound->Release();
	}
	group->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_ResolveSPJBoundaries()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *a_cols = nullptr;
	CColRefArray *b_cols = nullptr;
	CExpression *a = fixture.PexprLogicalGet("a", 2, &a_cols);
	CExpression *predicate = fixture.PexprPredAtom((*a_cols)[0]);
	CExpression *inner_select = fixture.PexprLogicalSelect(a, predicate);
	predicate->Release();
	predicate = fixture.PexprPredAtom((*a_cols)[1]);
	CExpression *outer_select =
		fixture.PexprLogicalSelect(inner_select, predicate);
	predicate->Release();
	CExpression *b = fixture.PexprLogicalGet("b", 1, &b_cols);
	CExpression *join_predicate =
		fixture.PexprEqPred((*a_cols)[0], (*b_cols)[0]);
	CExpression *join = fixture.PexprLogicalInnerJoin(
		outer_select, b, join_predicate);
	join_predicate->Release();

	CWStringDynamic errors(mp);
	const CHAR *config =
		"experiment: boundary-test\n"
		"cardinalities:\n"
		"  - relations: [a]\n"
		"    rows: 7\n"
		"  - relations: [b, a]\n"
		"    rows: 11.5\n";
	CDSLStatsExperimentSnapshot *snapshot =
		CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp, config, join, &errors);
	BOOL valid = nullptr != snapshot;
	if (valid)
	{
		const auto *base = snapshot->Ptarget(outer_select);
		const auto *joined = snapshot->Ptarget(join);
		valid = nullptr != base && 7.0 == base->m_rows && nullptr != joined &&
			11.5 == joined->m_rows && nullptr == snapshot->Ptarget(inner_select) &&
			nullptr == snapshot->Ptarget(a);
		ULONG index = 99;
		valid = valid && snapshot->FRequestIndex(outer_select->Pop(), &index) && index == 0 &&
			snapshot->FRequestIndex(join->Pop(), &index) && index == 1 &&
			!snapshot->FRequestIndex(inner_select->Pop(), &index) && index == 1 &&
			!snapshot->FRequestIndex(a->Pop(), &index) && nullptr == join->Pstats();
	}

	GPOS_DELETE(snapshot);
	errors.Reset();
	snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
		mp,
		"experiment: discover-test\n"
		"discover: true\n"
		"cardinalities:\n",
		join, &errors);
	valid = valid && nullptr != snapshot && 5 == snapshot->UlTargets() &&
		nullptr != snapshot->Ptarget(outer_select) &&
		nullptr != snapshot->Ptarget(b) && nullptr != snapshot->Ptarget(join) &&
		nullptr != snapshot->Ptarget(inner_select) &&
		nullptr != snapshot->Ptarget(a);
	if (nullptr != snapshot)
	{
		ULONG index = 99;
		valid = valid && !snapshot->FRequestIndex(join->Pop(), &index) &&
			!snapshot->FRequestIndex(a->Pop(), &index) && index == 99;
	}
	GPOS_DELETE(snapshot);
	// Discovery must not create a second target for an explicitly selected
	// SPJ expression. Both a base scan and the outermost select are boundaries.
	for (CExpression *selected : {a, outer_select})
	{
		std::ostringstream explicit_config;
		explicit_config << "experiment: explicit-with-discovery\ndiscover: true\ncardinalities:\n"
			<< "  - expression: " << CDSLStatsExperimentSnapshot::Fingerprint(mp, selected)
			<< "\n    operator: " << selected->Pop()->SzId() << "\n    rows: 17\n";
		errors.Reset();
		snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp, explicit_config.str().c_str(), join, &errors);
		const auto *target = nullptr == snapshot ? nullptr : snapshot->Ptarget(selected);
		valid = valid && nullptr != target && target->m_inject && target->m_rows == 17 &&
			snapshot->UlTargets() == 5 && errors.Length() == 0;
		if (nullptr != snapshot)
		{
			ULONG index = 99;
			valid = valid && snapshot->FRequestIndex(selected->Pop(), &index) && index == 0;
			ULONG injected = 0;
			for (const auto &entry : snapshot->Targets())
				injected += entry.m_inject ? 1 : 0;
			valid = valid && injected == 1;
		}
		GPOS_DELETE(snapshot);
		if (selected == outer_select)
		{
			explicit_config << "  - relations: [a]\n    rows: 23\n";
			errors.Reset();
			snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
				mp, explicit_config.str().c_str(), join, &errors);
			valid = valid && nullptr == snapshot && errors.Length() > 0;
			GPOS_DELETE(snapshot);
		}
	}
	join->Release();
	b->Release();
	outer_select->Release();
	inner_select->Release();
	a->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_ExpressionFingerprintRoundTrip()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CColRefArray *cols = nullptr;
	CExpression *get = fixture.PexprLogicalGet("a", 1, &cols);
	CExpression *agg = fixture.PexprLogicalGbAgg(get, cols);
	CWStringDynamic errors(mp);
	CDSLStatsExperimentSnapshot *snapshot =
		CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp,
			"experiment: discover-expression\n"
			"discover: true\n"
			"cardinalities:\n",
			agg, &errors);
	const SDSLStatsExperimentTarget *discovered =
		nullptr == snapshot ? nullptr : snapshot->Ptarget(agg);
	BOOL valid = nullptr != discovered && discovered->m_relations.empty() &&
		"CLogicalGbAgg" == discovered->m_operator &&
		16 == discovered->m_fingerprint.size();
	std::string fingerprint =
		nullptr == discovered ? "" : discovered->m_fingerprint;
	GPOS_DELETE(snapshot);

	std::ostringstream config;
	config << "experiment: inject-expression\n"
			   << "cardinalities:\n"
			   << "  - expression: " << fingerprint << "\n"
			   << "    operator: CLogicalGbAgg\n"
			   << "    rows: 13\n";
	errors.Reset();
	snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
		mp, config.str().c_str(), agg, &errors);
	const SDSLStatsExperimentTarget *injected =
		nullptr == snapshot ? nullptr : snapshot->Ptarget(agg);
	valid = valid && nullptr != injected && injected->m_inject &&
		13.0 == injected->m_rows && nullptr == snapshot->Ptarget(get);

	GPOS_DELETE(snapshot);
	agg->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}

GPOS_RESULT
CDSLStatsExperimentTest::EresUnittest_StrictInput()
{
	CAutoMemoryPool amp;
	CMemoryPool *mp = amp.Pmp();
	CDSLTestFixture fixture(mp);
	CExpression *get = fixture.PexprLogicalGet("a", 1);
	CWStringDynamic errors(mp);
	const CHAR *duplicate =
		"experiment: invalid\n"
		"cardinalities:\n"
		"  - relations: [a]\n"
		"    rows: 1\n"
		"  - relations: [a]\n"
		"    rows: 2\n";
	CDSLStatsExperimentSnapshot *snapshot =
		CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp, duplicate, get, &errors);
	BOOL valid = nullptr == snapshot && 0 < errors.Length();
	GPOS_DELETE(snapshot);

	// Parsing requests is independent of runtime target resolution. In
	// particular, no metadata lookup or derived statistics are needed here.
	std::string id;
	std::vector<SDSLStatsExperimentRequest> requests;
	BOOL discover = false;
	const CHAR *unbound = "experiment: requested\ndiscover: true\ncardinalities:\n"
		"- relations: [z, a]\n  rows: 12.25\n"
		"- expression: ABCDEF0123456789\n  operator: CLogicalGet\n  rows: 96\n";
	errors.Reset();
	valid = valid && CDSLStatsExperimentSnapshot::FParseRequests(
		unbound, &id, &requests, &discover, &errors);
	valid = valid && id == "requested" && discover && requests.size() == 2 &&
		requests[0].m_aliases == std::vector<std::string>({"a", "z"}) &&
		requests[0].m_rows == 12.25 && requests[1].m_rows == 96 &&
		requests[1].m_fingerprint == "abcdef0123456789" &&
		requests[1].m_operator == "CLogicalGet" && 0 == errors.Length();
	snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(mp, unbound, get, &errors);
	valid = valid && nullptr == snapshot && 0 < errors.Length();
	GPOS_DELETE(snapshot);
	for (const CHAR *invalid : {duplicate,
		"experiment: bad\ncardinalities:\n- expression: abcdef0123456789\n rows: 2\n",
		"experiment: bad\ncardinalities:\n- relations: [a]\n rows: 2\n unknown: 3\n",
		"experiment: bad\ntemplate_bindings: true\ncardinalities:\n",
		"experiment: bad\ntrace_rule_edges: no\ncardinalities:\n",
		"experiment: bad\ntrace_rule_edges: false\ntrace_rule_edges: true\ncardinalities:\n",
		"experiment: bad\ntemplate_root: r\ntemplate_bindings: yes\ncardinalities:\n",
		"experiment: bad\ntemplate_root: r\ntemplate_bindings: true\ntemplate_bindings: false\ncardinalities:\n"})
	{
		errors.Reset();
		valid = valid && !CDSLStatsExperimentSnapshot::FParseRequests(
			invalid, &id, &requests, &discover, &errors) && 0 < errors.Length();
		// Failed calls must not publish partial inputs or erase the last result.
		valid = valid && id == "requested" && discover && requests.size() == 2;
	}

	// Positive fractional estimates below MinRows violate downstream join
	// scale-factor invariants. Reject at the experiment boundary, never clamp.
	for (const CHAR *rows : {"0", "0.5", "nan", "inf"})
	{
		std::ostringstream invalid_rows;
		invalid_rows << "experiment: invalid-rows\ncardinalities:\n"
					 << "  - relations: [a]\n    rows: " << rows << "\n";
		errors.Reset();
		snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
			mp, invalid_rows.str().c_str(), get, &errors);
		valid = valid && nullptr == snapshot && 0 < errors.Length();
		GPOS_DELETE(snapshot);
		errors.Reset();
		valid = valid && !CDSLStatsExperimentSnapshot::FParseRequests(
			invalid_rows.str().c_str(), &id, &requests, &discover, &errors) &&
			0 < errors.Length();
	}
	errors.Reset();
	valid = valid && CDSLStatsExperimentSnapshot::FParseRequests(
		"experiment: observe\ncardinalities:\n", &id, &requests, &discover, &errors) &&
		id == "observe" && !discover && requests.empty();

	CColRefArray *cols = nullptr;
	CExpression *repeated = fixture.PexprLogicalGet("repeated", 1, &cols);
	CExpression *predicate = fixture.PexprEqPred((*cols)[0], (*cols)[0]);
	CExpression *join =
		fixture.PexprLogicalInnerJoin(repeated, repeated, predicate);
	predicate->Release();
	std::ostringstream ambiguous;
	ambiguous << "experiment: ambiguous\n"
			  << "cardinalities:\n"
			  << "  - expression: "
			  << CDSLStatsExperimentSnapshot::Fingerprint(mp, repeated) << "\n"
			  << "    operator: CLogicalGet\n"
			  << "    rows: 3\n";
	errors.Reset();
	snapshot = CDSLStatsExperimentSnapshot::PsnapshotLoadBuffer(
		mp, ambiguous.str().c_str(), join, &errors);
	valid = valid && nullptr == snapshot && 0 < errors.Length();
	GPOS_DELETE(snapshot);
	join->Release();
	repeated->Release();
	get->Release();
	return valid ? GPOS_OK : GPOS_FAILED;
}
