//---------------------------------------------------------------------------
// Lossless, addressable ORCA-plan view for DSL rule mining.
//---------------------------------------------------------------------------
#include "CDSLPlanText.h"
#include "gpopt/xforms/CSubqueryHandler.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLIntegerRange.h"
#include "gpopt/dsl/CDSLPlanTemplate.h"
#include "gpopt/base/CKeyCollection.h"
#include "gpopt/base/CColRefTable.h"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <map>
#include <sstream>
#include <unordered_set>
#include <utility>

#include "gpopt/search/CGroupProxy.h"
#include "gpopt/base/CDrvdPropRelational.h"
#include "gpos/error/CAutoTrace.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/common/CAutoRg.h"
#include "gpos/io/COstreamString.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/mdcache/CMDAccessor.h"
#include "naucrates/md/IMDRelation.h"
#include "gpopt/base/CCTEInfo.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/base/CDistributionSpec.h"
#include "gpopt/base/CDistributionSpecHashed.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/operators/CExpression.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/operators/CLogicalCTEConsumer.h"
#include "gpopt/operators/CLogicalCTEProducer.h"
#include "gpopt/operators/CLogicalAssert.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalBitmapTableGet.h"
#include "gpopt/operators/CLogicalGet.h"
#include "gpopt/operators/CLogicalIndexGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGbAggDeduplicate.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarArray.h"
#include "gpopt/operators/CScalarBitmapIndexProbe.h"
#include "gpopt/operators/CScalarArrayCmp.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarCast.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarFunc.h"
#include "gpopt/operators/CScalarWindowFunc.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarSortGroupClause.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryQuantified.h"
#include "gpopt/search/CGroupExpression.h"
#include "naucrates/base/IDatumInt2.h"
#include "naucrates/base/IDatumInt4.h"
#include "naucrates/base/IDatumInt8.h"
#include "naucrates/base/IDatumBool.h"
#include "naucrates/base/IDatumOid.h"

using namespace gpopt;

using dslplan::SymbolText;

std::string
dslplan::Text(CMemoryPool *mp, const WCHAR *value)
{
	CAutoRg<CHAR> text(CUtils::CreateMultiByteCharStringFromWCString(mp, const_cast<WCHAR *>(value)));
	return text.Rgt();
}

std::string
dslplan::SymbolText(CMemoryPool *mp, const CDSLSymbol *symbol)
{
	return Text(mp, symbol->PstrName()->GetBuffer());
}

namespace
{
// Read stored semantic enums only; no metadata/statistics derivation or
// debug-text parsing. A category is not full operator/function identity.
const CHAR *ScalarKind(const COperator *op)
{
	if (const auto *cmp = dynamic_cast<const CScalarCmp *>(op))
	{
		switch (cmp->ParseCmpType())
		{
			case IMDType::EcmptEq: return "eq";
			case IMDType::EcmptNEq: return "neq";
			case IMDType::EcmptL: return "lt";
			case IMDType::EcmptLEq: return "le";
			case IMDType::EcmptG: return "gt";
			case IMDType::EcmptGEq: return "ge";
			case IMDType::EcmptIDF: return "distinct";
			case IMDType::EcmptOther: return "other";
		}
	}
	if (const auto *boolean = dynamic_cast<const CScalarBoolOp *>(op))
	{
		switch (boolean->Eboolop())
		{
			case CScalarBoolOp::EboolopAnd: return "and";
			case CScalarBoolOp::EboolopOr: return "or";
			case CScalarBoolOp::EboolopNot: return "not";
			default: break;
		}
	}
	if (const auto *test = dynamic_cast<const CScalarBooleanTest *>(op))
	{
		switch (test->Ebt())
		{
			case CScalarBooleanTest::EbtIsTrue: return "is_true";
			case CScalarBooleanTest::EbtIsNotTrue: return "is_not_true";
			case CScalarBooleanTest::EbtIsFalse: return "is_false";
			case CScalarBooleanTest::EbtIsNotFalse: return "is_not_false";
			case CScalarBooleanTest::EbtIsUnknown: return "is_unknown";
			case CScalarBooleanTest::EbtIsNotUnknown: return "is_not_unknown";
			default: break;
		}
	}
	return nullptr;
}

// Send the inline PostgreSQL numeric payload as host-independent 16-bit words.
// A compressed or external varlena cannot be interpreted from this buffer.
bool
WriteNumericConstant(std::ostream &out, gpnaucrates::IDatum *datum)
{
	if (!datum->MDId()->Equals(&CMDIdGPDB::m_mdid_numeric))
		return false;
	if (datum->IsNull())
	{
		out << ",\"constant\":{\"kind\":\"pg_numeric_words\",\"is_null\":true,\"value_observed\":true,\"value\":null}";
		return true;
	}
	const auto *bytes = datum->GetByteArrayValue();
	const auto size = datum->Size();
	if (bytes == nullptr || size < 3 || size >= (1U << 30))
		return false;
	const std::uint16_t one = 1;
	const bool little = *reinterpret_cast<const unsigned char *>(&one) == 1;
	unsigned int offset = 1;
	if (size > 127 || bytes[0] != (little ? (size << 1) + 1 : size + 128))
	{
		std::uint32_t header;
		if (size < sizeof(header))
			return false;
		std::memcpy(&header, bytes, sizeof(header));
		if (header != (little ? size << 2 : size))
			return false;
		offset = sizeof(header);
	}
	if (size <= offset || (size - offset) % 2 != 0)
		return false;
	out << ",\"constant\":{\"kind\":\"pg_numeric_words\",\"is_null\":false,\"value_observed\":true,\"value\":[";
	for (auto i = offset; i < size; i += 2)
	{
		std::uint16_t word;
		std::memcpy(&word, bytes + i, sizeof(word));
		if (i != offset) out << ',';
		out << word;
	}
	out << "]}";
	return true;
}

void ConstantContext(std::ostream &out, gpnaucrates::IDatum *datum)
{
	using namespace gpnaucrates;
	if (WriteNumericConstant(out, datum))
		return;
	const CHAR *kinds[] = {"int2", "int4", "int8", "bool", "oid", "generic"};
	static_assert(GPOS_ARRAY_SIZE(kinds) == IMDType::EtiGeneric + 1, "datum kinds changed");
	const auto type = datum->GetDatumType();
	const BOOL known_type = IMDType::EtiInt2 <= type && type < IMDType::EtiGeneric;
	const BOOL is_null = datum->IsNull();
	out << ",\"constant\":{\"kind\":\"" << (known_type ? kinds[type] : "generic")
		<< "\",\"is_null\":" << (is_null ? "true" : "false")
		<< ",\"value_observed\":" << (is_null || known_type ? "true" : "false")
		<< ",\"value\":";
	// Generic datum statistics mappings can be lossy (or hashes). They are
	// never a substitute for a typed SQL literal, including for non-null values.
	if (is_null || !known_type)
		out << "null";
	else
	{
		switch (type)
		{
			case IMDType::EtiInt2: out << dynamic_cast<IDatumInt2 *>(datum)->Value(); break;
			case IMDType::EtiInt4: out << dynamic_cast<IDatumInt4 *>(datum)->Value(); break;
			case IMDType::EtiInt8: out << dynamic_cast<IDatumInt8 *>(datum)->Value(); break;
			case IMDType::EtiBool: out << (dynamic_cast<IDatumBool *>(datum)->GetValue() ? "true" : "false"); break;
			case IMDType::EtiOid: out << dynamic_cast<IDatumOid *>(datum)->OidValue(); break;
			default: break;
		}
	}
	out << "}";
}

std::string
JsonString(const std::string &value)
{
	std::ostringstream out;
	out << '"';
	for (const unsigned char ch : value)
	{
		switch (ch)
		{
			case '"': out << "\\\""; break;
			case '\\': out << "\\\\"; break;
			case '\b': out << "\\b"; break;
			case '\f': out << "\\f"; break;
			case '\n': out << "\\n"; break;
			case '\r': out << "\\r"; break;
			case '\t': out << "\\t"; break;
			default:
				if (ch < 0x20)
					out << "\\u00" << "0123456789abcdef"[ch >> 4]
						<< "0123456789abcdef"[ch & 15];
				else
					out << ch;
		}
	}
	out << '"';
	return out.str();
}

std::string
OperatorText(CMemoryPool *mp, const CExpression *expr)
{
	CWStringDynamic printed(mp);
	COstreamString os(&printed);
	expr->Pop()->OsPrint(os);
	return dslplan::Text(mp, printed.GetBuffer());
}

std::string
MetadataId(CMemoryPool *mp, IMDId *id)
{
	return JsonString(dslplan::Text(mp, id->GetBuffer()));
}

void
AppendDatum(CMemoryPool *mp, std::ostream &out, IDatum *datum)
{
	out << "{\"type\":" << MetadataId(mp, datum->MDId())
		<< ",\"typmod\":" << datum->TypeModifier();
	ConstantContext(out, datum);
	out << '}';
}

void
AppendScanRanges(std::ostringstream *out, CExpression *expr, const CColRefArray *layout)
{
	// Observation must not fetch relation metadata for standalone plan trees.
	auto *ctx = COptCtxt::PoctxtFromTLS();
	if (!ctx) return;
	auto *relationId = CLogicalGet::PopConvert(expr->Pop())->Ptabdesc()->MDId();
	const auto *relation = dynamic_cast<const IMDRelation *>(ctx->Pmda()->LookupLocal(relationId));
	if (!relation || relation->CheckConstraintCount() == 0) return;
	bool first = true;
	for (ULONG i = 0; i < layout->Size(); ++i)
	{
		const auto *column = (*layout)[i];
		const auto *id = column->RetrieveType()->MDId();
		if (!column->FObservable() || IMDId::EmdidGeneral != id->MdidType()) continue;
		const OID type = CMDIdGPDB::CastMdid(id)->Oid();
		if (type != GPDB_INT2 && type != GPDB_INT4 && type != GPDB_INT8) continue;
		auto range = dslproperties::SIntegerRange::Domain(type);
		if (!range.NarrowFromScan(expr, column)) continue;
		*out << (first ? ",\"integer_ranges\":[" : ",")
			 << '[' << column->Id() << ',' << range.lo << ',' << range.hi << ']';
		first = false;
	}
	if (!first) *out << ']';
}

void
AppendColumn(CMemoryPool *mp, std::ostringstream *out, const CColRef *column)
{
	*out << "{\"id\":" << column->Id() << ",\"type\":"
		<< MetadataId(mp, column->RetrieveType()->MDId())
		<< ",\"typmod\":" << column->TypeModifier();
	if (const OID domain = dslproperties::GroupingComparisonDomain(column->RetrieveType()))
	{
		const IMDType *type = column->RetrieveType();
		const OID oid = CMDIdGPDB::CastMdid(type->MDId())->Oid();
		if (oid >= 16384)  // PostgreSQL FirstNormalObjectId
		{
			IMDId *eq = type->GetMdidForCmpType(IMDType::EcmptEq);
			*out << ",\"catalog_grouping\":{\"type\":" << oid
				 << ",\"equality\":" << CMDIdGPDB::CastMdid(eq)->Oid()
				 << ",\"domain\":" << domain;
			if (CMDIdGPDB::CastMdid(eq)->Oid() >= 16384)
				*out << ",\"access\":\"integer_hash\"";
			*out << '}';
		}
		else
			*out << ",\"grouping_component\":" << domain;
	}
	if (dslproperties::FBytewiseJsonbGrouping(column->RetrieveType()))
		*out << ",\"bytewise_jsonb_grouping\":true";
	*out << '}';
}

void
AppendColumns(CMemoryPool *mp, std::ostringstream *out, const CColRefSet *columns)
{
	*out << '[';
	CColRefSetIter iter(*columns);
	BOOL first = true;
	while (iter.Advance())
	{
		const CColRef *column = iter.Pcr();
		if (!first)
			*out << ',';
		first = false;
		AppendColumn(mp, out, column);
	}
	*out << ']';
}

void
AppendColumns(CMemoryPool *mp, std::ostringstream *out, const CColRefArray *columns)
{
	*out << '[';
	for (ULONG i = 0; i < columns->Size(); ++i)
	{
		if (i) *out << ',';
		AppendColumn(mp, out, (*columns)[i]);
	}
	*out << ']';
}

BOOL AppendBoundExpression(CMemoryPool *mp, std::ostringstream *out,
	const CExpression *expression);

void
AppendOrderSpec(CMemoryPool *mp, std::ostringstream *out, const COrderSpec *order)
{
	*out << '[';
	for (ULONG i = 0; i < order->UlSortColumns(); ++i)
	{
		if (i) *out << ',';
		*out << "{\"column\":";
		AppendColumn(mp, out, order->Pcr(i));
		*out << ",\"comparison_mdid\":" << MetadataId(mp, order->GetMdIdSortOp(i))
			<< ",\"null_treatment\":" << order->Ent(i) << '}';
	}
	*out << ']';
}

void
AppendOrderSpecs(CMemoryPool *mp, std::ostringstream *out, const COrderSpecArray *orders)
{
	*out << '[';
	for (ULONG i = 0; i < orders->Size(); ++i)
	{
		if (i) *out << ',';
		AppendOrderSpec(mp, out, (*orders)[i]);
	}
	*out << ']';
}

BOOL
AppendWindowFrames(CMemoryPool *mp, std::ostringstream *out, const CWindowFrameArray *frames)
{
	BOOL complete = true;
	*out << '[';
	for (ULONG i = 0; i < frames->Size(); ++i)
	{
		if (i) *out << ',';
		const CWindowFrame *frame = (*frames)[i];
		// An unspecified frame must not be reinterpreted as a concrete RANGE frame.
		if (frame == CWindowFrame::PwfEmpty())
		{
			*out << "{\"empty\":true}";
			continue;
		}
		*out << "{\"empty\":false,\"mode\":" << frame->Efs()
			<< ",\"leading\":" << frame->EfbLeading()
			<< ",\"trailing\":" << frame->EfbTrailing()
			<< ",\"exclusion\":" << frame->Efes()
			<< ",\"start_in_range_function\":" << frame->StartInRangeFunc()
			<< ",\"end_in_range_function\":" << frame->EndInRangeFunc()
			<< ",\"in_range_collation\":" << frame->InRangeColl()
			<< ",\"in_range_ascending\":" << (frame->InRangeAsc() ? "true" : "false")
			<< ",\"in_range_nulls_first\":" << (frame->InRangeNullsFirst() ? "true" : "false");
		for (BOOL leading : {true, false})
		{
			*out << (leading ? ",\"leading_offset\":" : ",\"trailing_offset\":");
			const CExpression *offset = leading ? frame->PexprLeading() : frame->PexprTrailing();
			if (offset)
				complete &= AppendBoundExpression(mp, out, offset);
			else
				*out << "null";
		}
		*out << '}';
	}
	*out << ']';
	return complete;
}

// These are native metadata facts, not a certificate of row layout or rule
// equivalence. Column sets have no SELECT-list order; ProjectElement paths do.
BOOL
AppendColumnFacts(CMemoryPool *mp, std::ostringstream *out, const CExpression *expr)
{
	if (!expr->Pop()->FLogical() && !expr->Pop()->FScalar())
		return true;
	BOOL complete = true;
	// Property derivation populates caches without changing the source tree.
	CExpression *derived = const_cast<CExpression *>(expr);
	*out << ",\"column_facts\":{";
	if (expr->Pop()->FLogical())
	{
		*out << "\"output\":";
		AppendColumns(mp, out, derived->DeriveOutputColumns());
		*out << ",\"outer\":";
		AppendColumns(mp, out, derived->DeriveOuterReferences());
		*out << ",\"implicit_system_columns\":[";
		CColRefSetIter output_iter(*derived->DeriveOutputColumns());
		BOOL first_implicit = true;
		while (output_iter.Advance())
		{
			if (output_iter.Pcr()->FObservable()) continue;
			if (!first_implicit) *out << ',';
			first_implicit = false;
			AppendColumn(mp, out, output_iter.Pcr());
		}
		*out << ']';
		// A column set is not a row layout; preserve declared positional ports.
		const CColRefArray *layout = nullptr;
		const auto *get = dynamic_cast<const CLogicalGet *>(expr->Pop());
		const auto *index = dynamic_cast<const CLogicalIndexGet *>(expr->Pop());
		const auto *bitmap = dynamic_cast<const CLogicalBitmapTableGet *>(expr->Pop());
		if (const auto *consumer = dynamic_cast<const CLogicalCTEConsumer *>(expr->Pop()))
		{
			*out << ",\"cte_id\":" << consumer->UlCTEId();
			layout = consumer->Pdrgpcr();
		}
		if (const auto *producer = dynamic_cast<const CLogicalCTEProducer *>(expr->Pop()))
		{
			*out << ",\"cte_id\":" << producer->UlCTEId();
			layout = producer->Pdrgpcr();
		}
		if (const auto *anchor = dynamic_cast<const CLogicalCTEAnchor *>(expr->Pop()))
		{
			*out << ",\"cte_id\":" << anchor->Id() << ",\"cte_producer\":";
			// Capture the registered definition once at its scope, never inline consumers.
			complete &= AppendBoundExpression(mp, out,
				COptCtxt::PoctxtFromTLS()->Pcteinfo()->PexprCTEProducer(anchor->Id()));
		}
		if (const auto *apply = dynamic_cast<const CLogicalApply *>(expr->Pop()))
		{
			const CHAR *origin = nullptr;
			switch (apply->EopidOriginSubq())
			{
				case COperator::EopScalarSubquery: origin = "scalar"; break;
				case COperator::EopScalarSubqueryAny: origin = "any"; break;
				case COperator::EopScalarSubqueryAll: origin = "all"; break;
				case COperator::EopScalarSubqueryExists: origin = "exists"; break;
				case COperator::EopScalarSubqueryNotExists: origin = "not_exists"; break;
				case COperator::EopSentinel:
					if (apply->Eopid() == COperator::EopLogicalLeftSemiApply ||
						apply->Eopid() == COperator::EopLogicalLeftAntiSemiApply)
						origin = "none";
					break;
				default: break;
			}
			if (apply->Eopid() == COperator::EopLogicalLeftAntiSemiApply &&
				apply->EopidOriginSubq() == COperator::EopScalarSubqueryAll && expr->Arity() == 3)
			{
				const BOOL safe = CSubqueryHandler::FAllSubqueryIsNullSafe(
					mp, (*expr)[0], (*expr)[1], (*expr)[2]);
				*out << ",\"apply_all_null_safe\":" << (safe ? "true" : "false");
			}
			*out << ",\"apply_origin\":" << (origin ? JsonString(origin) : "null")
				<< ",\"apply_correlated\":" << (apply->FCorrelated() ? "true" : "false")
				<< ",\"apply_inner_columns\":";
			if (apply->PdrgPcrInner())
				AppendColumns(mp, out, apply->PdrgPcrInner());
			else
				*out << "null";
		}
		if (const auto *limit = dynamic_cast<const CLogicalLimit *>(expr->Pop()))
		{
			*out << ",\"limit_global\":" << (limit->FGlobal() ? "true" : "false")
				<< ",\"limit_has_count\":" << (limit->FHasCount() ? "true" : "false")
				<< ",\"limit_ordered\":" << (limit->Pos()->IsEmpty() ? "false" : "true")
				<< ",\"limit_top_dml\":" << (limit->IsTopLimitUnderDMLorCTAS() ? "true" : "false");
			*out << ",\"limit_order_keys\":";
			AppendOrderSpec(mp, out, limit->Pos());
		}
		if (const auto *window = dynamic_cast<const CLogicalSequenceProject *>(expr->Pop()))
		{
			*out << ",\"window_stage\":" << window->Pspt()
				<< ",\"window_unpartitioned\":" <<
				(CDistributionSpec::EdtSingleton == window->Pds()->Edt() ? "true" : "false")
				<< ",\"window_ordered\":" << (window->FHasOrderSpecs() ? "true" : "false")
				<< ",\"window_framed\":" << (window->FHasFrameSpecs() ? "true" : "false");
			*out << ",\"window_partition\":";
			if (CDistributionSpec::EdtSingleton == window->Pds()->Edt())
				*out << "{\"kind\":\"singleton\"}";
			else if (const auto *hashed = dynamic_cast<const CDistributionSpecHashed *>(window->Pds()))
			{
				*out << "{\"kind\":\"hashed\",\"nulls_colocated\":"
					<< (hashed->FNullsColocated() ? "true" : "false") << ",\"expressions\":[";
				for (ULONG i = 0; i < hashed->Pdrgpexpr()->Size(); ++i)
				{
					if (i) *out << ',';
					complete &= AppendBoundExpression(mp, out, (*hashed->Pdrgpexpr())[i]);
				}
				*out << "],\"opfamilies\":";
				if (const auto *families = hashed->Opfamilies())
				{
					*out << '[';
					for (ULONG i = 0; i < families->Size(); ++i)
						*out << (i ? "," : "") << MetadataId(mp, (*families)[i]);
					*out << ']';
				}
				else
					*out << "null";
				*out << '}';
			}
			else
			{
				*out << "null";
				complete = false;
			}
			*out << ",\"window_orders\":";
			AppendOrderSpecs(mp, out, window->Pdrgpos());
			*out << ",\"window_frames\":";
			complete &= AppendWindowFrames(mp, out, window->Pdrgpwf());
		}
		if (const auto *assertion = dynamic_cast<const CLogicalAssert *>(expr->Pop()))
		{
			const auto *error = assertion->Pexc();
			*out << ",\"assertion_sqlstate\":";
			if (nullptr != error && nullptr != error->GetSQLState())
				*out << JsonString(error->GetSQLState());
			else
				*out << "null";
		}
		if (const auto *aggregate = dynamic_cast<const CLogicalGbAgg *>(expr->Pop()))
		{
			*out << ",\"grouping_columns\":";
			AppendColumns(mp, out, aggregate->Pdrgpcr());
			if (const auto *dedup = dynamic_cast<const CLogicalGbAggDeduplicate *>(aggregate))
			{
				*out << ",\"dedup_key_columns\":";
				AppendColumns(mp, out, dedup->PdrgpcrKeys());
			}
			*out << ",\"minimal_grouping_columns\":";
			if (const auto *minimal = aggregate->PdrgpcrMinimal())
				AppendColumns(mp, out, minimal);
			else
				*out << "null";
			*out << ",\"aggregate_global\":" << (aggregate->FGlobal() ? "true" : "false")
				<< ",\"generates_duplicates\":" << (aggregate->FGeneratesDuplicates() ? "true" : "false");
		}
		if (const auto *set = dynamic_cast<const CLogicalSetOp *>(expr->Pop()))
		{
			layout = set->PdrgpcrOutput();
			*out << ",\"setop_inputs\":[";
			const auto *inputs = set->PdrgpdrgpcrInput();
			for (ULONG i = 0; i < inputs->Size(); ++i)
			{
				if (i) *out << ',';
				AppendColumns(mp, out, (*inputs)[i]);
			}
			*out << ']';
		}
		else if (get || index || bitmap)
		{
			const CTableDescriptor *table = nullptr;
			const CIndexDescriptor *access = nullptr;
			if (get)
			{
				layout = get->PdrgpcrOutput();
				table = get->Ptabdesc();
				AppendScanRanges(out, derived, layout);
			}
			else if (index)
			{
				layout = index->PdrgpcrOutput();
				table = index->Ptabdesc();
				access = index->Pindexdesc();
				*out << ",\"index_direction\":" << index->ScanDirection();
			}
			else
			{
				layout = bitmap->PdrgpcrOutput();
				table = bitmap->Ptabdesc();
				if (2 == expr->Arity() && COperator::EopScalarBitmapIndexProbe == (*expr)[1]->Pop()->Eopid())
				{
					const auto *probe = CScalarBitmapIndexProbe::PopConvert((*expr)[1]->Pop());
					if (table->MDId()->Equals(probe->Ptabdesc()->MDId()))
						access = probe->Pindexdesc();
				}
			}
			*out << ",\"relation_mdid\":" << MetadataId(mp, table->MDId());
			if (access)
			{
				*out << ",\"index_mdid\":" << MetadataId(mp, access->MDId())
					 << ",\"index_btree\":" << (IMDIndex::EmdindBtree == access->IndexType() ? "true" : "false");
			}
			*out << ",\"base_attribute_numbers\":[";
			for (ULONG i = 0; i < layout->Size(); ++i)
			{
				if (i) *out << ',';
				const auto *column = dynamic_cast<const CColRefTable *>((*layout)[i]);
				if (nullptr != column)
					*out << column->AttrNum();
				else
					*out << "null";
			}
			*out << ']';
			*out << ",\"unique_keys\":[";
			const CKeyCollection *keys = derived->DeriveKeyCollection();
			for (ULONG i = 0; nullptr != keys && i < keys->Keys(); ++i)
			{
				if (i) *out << ',';
				CColRefArray *columns = keys->PdrgpcrKey(mp, i);
				AppendColumns(mp, out, columns);
				columns->Release();
			}
			*out << ']';
		}
		else if (const auto *values = dynamic_cast<const CLogicalConstTableGet *>(expr->Pop()))
		{
			layout = values->PdrgpcrOutput();
			*out << ",\"constant_rows\":[";
			const auto *rows = values->Pdrgpdrgpdatum();
			for (ULONG i = 0; i < rows->Size(); ++i)
			{
				GPOS_CHECK_ABORT;
				if (i) *out << ',';
				*out << '[';
				const auto *row = (*rows)[i];
				for (ULONG j = 0; j < row->Size(); ++j)
				{
					if (j) *out << ',';
					AppendDatum(mp, *out, (*row)[j]);
				}
				*out << ']';
			}
			*out << ']';
		}
		*out << ",\"output_layout\":";
		if (nullptr != layout)
			AppendColumns(mp, out, layout);
		else
			*out << "null";
	}
	else
	{
		const CScalar *scalar = CScalar::PopConvert(expr->Pop());
		*out << "\"used\":";
		AppendColumns(mp, out, derived->DeriveUsedColumns());
		*out << ",\"defined\":";
		AppendColumns(mp, out, derived->DeriveDefinedColumns());
		if (CDSLMatchView::FScalarValue(expr))
		{
			*out << ",\"value_type\":" << MetadataId(mp, scalar->MdidType())
				<< ",\"value_typmod\":" << CDSLMatchView::ScalarValueTypeModifier(expr);
		}
		// Names are display text, not catalog identity. Argument types/order
		// remain on the existing child paths; IDs alone certify no semantics.
		if (nullptr != scalar->MdIdOp())
			*out << ",\"operator_mdid\":" << MetadataId(mp, scalar->MdIdOp());
		if (const auto *cmp = dynamic_cast<const CScalarArrayCmp *>(scalar))
		{
			if (CScalarArrayCmp::EarrcmpAny == cmp->Earrcmpt())
				*out << ",\"array_quantifier\":\"any\"";
			else if (CScalarArrayCmp::EarrcmpAll == cmp->Earrcmpt())
				*out << ",\"array_quantifier\":\"all\"";
		}
		// Folded arrays own their constants directly, outside the child tree.
		if (const auto *array = dynamic_cast<const CScalarArray *>(scalar);
			array && !array->FMultiDimensional() && 0 == expr->Arity())
		{
			const auto *items = array->PdrgPconst();
			*out << ",\"array_element_type\":" << MetadataId(mp, array->PmdidElem())
				<< ",\"array_elements\":[";
			for (ULONG i = 0; i < items->Size(); ++i)
			{
				GPOS_CHECK_ABORT;
				if (i) *out << ',';
				AppendDatum(mp, *out, (*items)[i]->GetDatum());
			}
			*out << ']';
		}
		if (COperator::EopScalarWindowFunc == expr->Pop()->Eopid())
		{
			const auto *function = CScalarWindowFunc::PopConvert(expr->Pop());
			*out << ",\"function_mdid\":" << MetadataId(mp, function->FuncMdId())
				<< ",\"window_stage\":" << function->Ews()
				<< ",\"window_distinct\":" << (function->IsDistinct() ? "true" : "false")
				<< ",\"window_star\":" << (function->IsStarArg() ? "true" : "false")
				<< ",\"window_simple_aggregate\":" << (function->IsSimpleAgg() ? "true" : "false")
				<< ",\"window_aggregate\":" << (function->FAgg() ? "true" : "false")
				<< ",\"window_null_treatment\":" << function->GetNullTreatment();
		}
		else if (COperator::EopScalarFunc == expr->Pop()->Eopid())
		{
			const auto *function = CScalarFunc::PopConvert(expr->Pop());
			*out << ",\"function_mdid\":" << MetadataId(mp, function->FuncMdId())
				<< ",\"function_format\":" << function->FuncFormat()
				<< ",\"function_variadic\":" << (function->IsFuncVariadic() ? "true" : "false");
			if (function->ReturnsSet())
				*out << ",\"function_returns_set\":true,\"function_immutable\":"
					 << (function->EfsGetFunctionStability() == IMDFunction::EfsImmutable ? "true" : "false");
		}
		else if (COperator::EopScalarCast == expr->Pop()->Eopid())
		{
			const auto *cast = CScalarCast::PopConvert(expr->Pop());
			*out << ",\"function_mdid\":" << MetadataId(mp, cast->FuncMdId())
				<< ",\"binary_coercible\":" << (cast->IsBinaryCoercible() ? "true" : "false");
		}
		else if (COperator::EopScalarSortGroupClause == expr->Pop()->Eopid())
		{
			const auto *clause = CScalarSortGroupClause::PopConvert(expr->Pop());
			*out << ",\"sort_group_ref\":" << clause->Index()
				<< ",\"equality_operator_oid\":" << clause->EqOp()
				<< ",\"sort_operator_oid\":" << clause->SortOp();
		}
		else if (COperator::EopScalarAggFunc == expr->Pop()->Eopid())
		{
			const auto *aggregate = CScalarAggFunc::PopConvert(expr->Pop());
			*out << ",\"aggregate_mdid\":" << MetadataId(mp, aggregate->MDId())
				<< ",\"aggregate_stage\":" << aggregate->Eaggfuncstage()
				<< ",\"aggregate_kind\":" << aggregate->AggKind()
				<< ",\"aggregate_distinct\":" << (aggregate->IsDistinct() ? "true" : "false")
				<< ",\"aggregate_star\":" << (aggregate->IsAggStar() ? "true" : "false")
				<< ",\"aggregate_split\":" << (aggregate->FSplit() ? "true" : "false");
		}
		// A subquery may expose several columns. Its selected value is stored
		// on the scalar operator, not implied by the inner output order.
		if (const auto *subquery = dynamic_cast<const CScalarSubquery *>(scalar))
		{
			*out << ",\"subquery_column\":";
			AppendColumn(mp, out, subquery->Pcr());
			*out << ",\"generated_by_exists\":" << (subquery->FGeneratedByExist() ? "true" : "false")
				<< ",\"generated_by_quantified\":" << (subquery->FGeneratedByQuantified() ? "true" : "false");
		}
		else if (const auto *subquery = dynamic_cast<const CScalarSubqueryQuantified *>(scalar))
		{
			*out << ",\"subquery_column\":";
			AppendColumn(mp, out, subquery->Pcr());
		}
	}
	*out << '}';
	return complete;
}

BOOL
AppendExpressionTree(CMemoryPool *mp, std::ostringstream *out,
	const CExpression *root, const std::string &root_path)
{
	std::vector<std::pair<const CExpression *, std::string>> pending{{root, root_path}};
	BOOL first = true;
	BOOL complete = true;
	while (!pending.empty())
	{
		const auto current = std::move(pending.back());
		pending.pop_back();
		if (!first)
			*out << ",";
		first = false;
		*out << "{\"path\":" << JsonString(current.second)
			<< ",\"operator\":" << JsonString(current.first->Pop()->SzId())
			<< ",\"operator_text\":" << JsonString(OperatorText(mp, current.first))
			<< ",\"arity\":" << current.first->Arity();
		CDSLPlanTemplate::AppendScalarContext(*out, current.first->Pop());
		complete &= AppendColumnFacts(mp, out, current.first);
		*out << '}';
		for (ULONG i = current.first->Arity(); i > 0; --i)
			pending.emplace_back((*current.first)[i - 1], current.second + "/" +
				std::to_string(i - 1));
	}
	return complete;
}

void
AppendOnce(std::vector<std::string> *values, const std::string &value)
{
	if (values->end() == std::find(values->begin(), values->end(), value))
		values->push_back(value);
}

std::vector<std::string>
DSLViews(const CExpression *expr, BOOL leaf)
{
	std::vector<std::string> views;
	const COperator::EOperatorId eopid = expr->Pop()->Eopid();
	for (ULONG op = EdslopInnerJoin; op < EdslopSentinel; ++op)
	{
		const EDslOpKind kind = static_cast<EDslOpKind>(op);
		if (!CDSLOpKindTable::FMatcherSupported(kind))
			continue;
		if (CDSLOpKindTable::Eopid(kind, false) == eopid)
			AppendOnce(&views, CDSLOpKindTable::SzName(kind));
		if (CDSLOpKindTable::Eopid(kind, true) == eopid &&
			CDSLOpKindTable::Eopid(kind, false) != eopid)
			AppendOnce(&views, std::string(CDSLOpKindTable::SzName(kind)) + "*");
	}
	if (COperator::EopLogicalSelect == eopid)
	{
		std::vector<const CExpression *> pending;
		for (ULONG i = 0; i < expr->Arity(); ++i)
			if ((*expr)[i]->Pop()->FScalar())
				pending.push_back((*expr)[i]);
		while (!pending.empty())
		{
			const CExpression *scalar = pending.back();
			pending.pop_back();
			switch (scalar->Pop()->Eopid())
			{
				case COperator::EopScalarSubqueryExists:
					AppendOnce(&views, "Exists");
					break;
				case COperator::EopScalarSubqueryNotExists:
					AppendOnce(&views, "NotExists");
					break;
				case COperator::EopScalarSubqueryAny:
					AppendOnce(&views, "InSubFilter");
					AppendOnce(&views, "Any");
					break;
				case COperator::EopScalarSubqueryAll:
					AppendOnce(&views, "All");
					break;
				default:
					break;
			}
			for (ULONG i = 0; i < scalar->Arity(); ++i)
				pending.push_back((*scalar)[i]);
		}
	}
	if (views.empty() && leaf)
		views.push_back("Input");
	return views;
}

// A routed binding may contain a group-bound leaf rather than a complete tree.
// Do not derive properties on that leaf or populate the live Memo's caches.
BOOL
AppendBoundExpression(CMemoryPool *mp, std::ostringstream *out, const CExpression *expression)
{
	GPOS_CHECK_STACK_SIZE;
	std::vector<const CExpression *> pending{expression};
	while (!pending.empty())
	{
		GPOS_CHECK_ABORT;
		const CExpression *node = pending.back();
		pending.pop_back();
		if (node->Pop()->FPattern() || (nullptr != node->Pgexpr() &&
			node->Arity() != node->Pgexpr()->Arity()))
		{
			*out << "null";
			return false;
		}
		for (ULONG i = 0; i < node->Arity(); ++i) pending.push_back((*node)[i]);
	}
	CAutoRef<UlongToColRefMap> columns(GPOS_NEW(mp) UlongToColRefMap(mp));
	CAutoRef<CExpression> copy(expression->PexprCopyWithRemappedColumns(mp, columns.Value(), false));
	BOOL complete;
	*out << CDSLPlanTemplate::Serialize(mp, copy.Value(), &complete);
	return complete;
}

// Address source captures using the already-validated definition graph.
using SourcePaths = std::map<const CDSLSymbol *, std::vector<std::string>>;

void
CollectCapturePaths(const CDSLSymbol *symbol, const std::string &path,
	const CDSLExpressionDefinitions *definitions, SourcePaths *paths)
{
	GPOS_CHECK_ABORT;
	(*paths)[symbol].push_back(path);
	const auto *definition = nullptr == definitions ? nullptr : definitions->Pdef(symbol);
	if (nullptr == definition || CDSLExpressionDefinitions::EMatch != definition->Binding())
		return;
	for (ULONG i = 0; i < definition->Arity(); ++i)
		CollectCapturePaths(definition->PsymOperand(i), path + '/' +
			CDSLExpressionDefinitions::SzBindingName(definition->Edslexpr()) + ':' +
			std::to_string(i), definitions, paths);
}

void
CollectSourcePaths(const CDSLOp *op, const std::string &path,
	const CDSLExpressionDefinitions *definitions, SourcePaths *paths,
	std::vector<const CDSLSymbol *> *symbols = nullptr)
{
	ULONG ordinals[EdslsymSentinel] = {};
	for (ULONG i = 0; i < op->Pdrgpsym()->Size(); ++i)
	{
		const CDSLSymbol *symbol = (*op->Pdrgpsym())[i];
		if (nullptr != symbols)
			symbols->push_back(symbol);
		CollectCapturePaths(symbol, path + '/' + CDSLOpKindTable::WcSymPrefix(symbol->Esymkind()) +
			':' + std::to_string(ordinals[symbol->Esymkind()]++), definitions, paths);
	}
	for (ULONG i = 0; i < op->UlChildren(); ++i)
		CollectSourcePaths((*op)[i], path + '/' + std::to_string(i), definitions, paths, symbols);
}

void
CollectInputPaths(const CDSLOp *op, const std::string &path, SourcePaths *paths)
{
	if (EdslopInput == op->Edslop())
		(*paths)[(*op->Pdrgpsym())[0]].push_back(path);
	for (ULONG i = 0; i < op->UlChildren(); ++i)
		CollectInputPaths((*op)[i], path + '/' + std::to_string(i), paths);
}

// Scalar wrappers are transparent in the snapshot's ordered relational frontier.
void
CollectCTEReaderPaths(const CExpression *expr, const std::string &raw, std::string path,
					  ULONG &next, std::map<std::string, std::string> *readers)
{
	GPOS_CHECK_STACK_SIZE;
	const bool logical = expr->Pop()->FLogical();
	if (logical && raw != "r")
		path += '/' + std::to_string(next++);
	if (COperator::EopLogicalCTEConsumer == expr->Pop()->Eopid())
		readers->emplace(raw, path);
	ULONG child_index = 0;
	for (ULONG i = 0; i < expr->Arity(); ++i)
		CollectCTEReaderPaths((*expr)[i], raw + '/' + std::to_string(i), path,
							  logical ? child_index : next, readers);
}

// Template input addresses are DSL paths; instantiation records raw operator child indices.
std::string
SharedInputs(CMemoryPool *mp, const CDSLRule *rule, const CExpression *target,
			const CDSLTargetInputOriginArray &origins)
{
	std::ostringstream groups;
	SourcePaths paths;
	std::map<std::string, std::string> readers;
	bool first = true;
	for (ULONG i = 0; i < rule->Pdrgpcon()->Size(); ++i)
	{
		const auto *constraint = (*rule->Pdrgpcon())[i];
		if (constraint->Edslcon() != EdslconTableShared)
			continue;
		if (first)
		{
			CollectInputPaths(rule->PfragTgt()->PopRoot(), "r", &paths);
			ULONG next = 0;
			CollectCTEReaderPaths(target, "r", "r", next, &readers);
		}
		groups << (first ? ",\"shared_inputs\":[" : ",") << '[';
		first = false;
		for (ULONG j = 0; j < constraint->Pdrgpsym()->Size(); ++j)
		{
			const CDSLSymbol *symbol = (*constraint->Pdrgpsym())[j];
			groups << (j ? "," : "") << "{\"symbol\":" << JsonString(SymbolText(mp, symbol))
				   << ",\"reads\":[";
			bool first_read = true;
			for (const auto &path : paths[symbol])
			{
				groups << (first_read ? "" : ",") << "{\"template_path\":" << JsonString(path);
				const auto origin = std::find_if(origins.begin(), origins.end(),
					[&](const SDSLTargetInputOrigin &entry) { return entry.m_template_path == path; });
				if (origin != origins.end())
				{
					const auto reader = readers.find(origin->m_expression_path);
					if (reader != readers.end())
						groups << ",\"plan_path\":" << JsonString(reader->second);
				}
				groups << '}';
				first_read = false;
			}
			groups << "]}";
		}
		groups << ']';
	}
	if (!first) groups << ']';
	return groups.str();
}

// Column arrays retain binding order, unlike the sets in plan column_facts.
// Unsupported payloads remain explicit; this does not validate a lowering.
std::string
SourceBindings(CMemoryPool *mp, const std::vector<const CDSLSymbol *> &symbols,
	const CDSLModel *model, const SourcePaths *paths, const CDSLRule *rule = nullptr)
{
	std::ostringstream out;
	BOOL complete = true;
	out << "{\"scope\":\"" << (nullptr == paths ? "materialized_constructor_symbols" :
		"matched_source_symbols") << "\",\"symbols\":[";
	for (ULONG i = 0; i < symbols.size(); ++i)
	{
		GPOS_CHECK_ABORT;
		const CDSLSymbol *symbol = symbols[i];
		CRefCount *value = model->PvalLookup(symbol);
		if (i) out << ',';
		out << "{\"symbol\":" << JsonString(SymbolText(mp, symbol))
			<< ",\"kind\":\"" << CDSLOpKindTable::WcSymPrefix(symbol->Esymkind())
			<< "\",\"bound\":" << (nullptr == value ? "false" : "true");
		CExpression *expression = dynamic_cast<CExpression *>(value);
		if (nullptr != expression)
		{
			out << ",\"expression\":";
			complete &= AppendBoundExpression(mp, &out, expression);
			if (nullptr != rule && EdslsymTable == symbol->Esymkind())
			{
				for (ULONG j = 0; j < rule->Pdrgpcon()->Size(); ++j)
				{
					const auto *con = (*rule->Pdrgpcon())[j];
					if (EdslconKeyAttrs != con->Edslcon() || symbol !=
						rule->Pexprdefs()->PsymRefRoot((*con->Pdrgpsym())[1]))
						continue;
					CAutoRef<CColRefArray> key(CDSLColumnDomain::PdrgpcrKey(mp, expression));
					if (nullptr != key.Value())
					{
						out << ",\"selected_key\":";
						AppendColumns(mp, &out, key.Value());
					}
					break;
				}
			}
		}
		else if (nullptr != value && (EdslsymAttrs == symbol->Esymkind() ||
			EdslsymSchema == symbol->Esymkind() || EdslsymRank == symbol->Esymkind()))
		{
			out << ",\"columns\":";
			AppendColumns(mp, &out, static_cast<CColRefArray *>(value));
		}
		else if (nullptr != value && (EdslsymFunc == symbol->Esymkind() ||
			EdslsymValueList == symbol->Esymkind()))
		{
			const auto *expressions = static_cast<CExpressionArray *>(value);
			out << ",\"expressions\":[";
			for (ULONG j = 0; j < expressions->Size(); ++j)
			{
				if (j) out << ',';
				complete &= AppendBoundExpression(mp, &out, (*expressions)[j]);
			}
			out << ']';
		}
		else if (nullptr != value && EdslsymOrder == symbol->Esymkind())
		{
			out << ",\"orders\":";
			AppendOrderSpecs(mp, &out, model->PdrgposOrder(symbol));
		}
		else if (nullptr != value && EdslsymFrame == symbol->Esymkind())
		{
			out << ",\"frames\":";
			complete &= AppendWindowFrames(mp, &out, model->PdrgpwfFrame(symbol));
		}
		else
		{
			// Unsupported payloads cannot silently become empty metadata.
			out << ",\"unsupported_payload\":true";
			complete = false;
		}
		if (const auto *context = model->PcontextScalar(symbol))
		{
			const CExpression *root = context->PexprRoot();
			BOOL same = root == expression;
			const BOOL functions = nullptr != value && EdslsymFunc == symbol->Esymkind();
			if (functions)
			{
				const auto *array = static_cast<CExpressionArray *>(value);
				same = COperator::EopScalarProjectList == root->Pop()->Eopid() &&
					root->Arity() == array->Size();
				for (ULONG j = 0; same && j < array->Size(); ++j)
				{
					const CExpression *item = (*root)[j];
					same = COperator::EopScalarProjectElement == item->Pop()->Eopid() &&
						1 == item->Arity() && (*item)[0] == (*array)[j];
				}
			}
			if (!same)
			{
				out << ",\"scalar_context\":null";
				complete = false;
			}
			else
			{
				// FUNC stores an array; the occurrence belongs to its labelled list.
				if (functions)
				{
					out << ",\"context_expression\":";
					complete &= AppendBoundExpression(mp, &out, root);
				}
				out << ",\"scalar_context\":{\"encoding\":\"native_scalar_child_indices\",\"path\":[";
				for (ULONG j = 0; j < context->Path().size(); ++j)
					out << (j ? "," : "") << context->Path()[j];
				out << "]}";
			}
		}
		if (nullptr != paths)
		{
			const auto locations = paths->find(symbol);
			out << ",\"source_paths\":[";
			if (locations != paths->end())
				for (ULONG j = 0; j < locations->second.size(); ++j)
					out << (j ? "," : "") << JsonString(locations->second[j]);
			else
				complete = false;
			out << ']';
		}
		out << '}';
	}
	out << "],\"complete\":" << (complete ? "true" : "false") << '}';
	return out.str();
}
}  // namespace

// Snapshot the child ports of every logical and scalar alternative. A scalar
// subquery can also lead to the captured group through a different parent.
void
CDSLPlanTemplate::TraceMemoGroup(CMemoryPool *mp, CGroup *group, ULONG stage, BOOL root)
{
	CAutoTrace trace(mp);
	auto &out = trace.Os();
	out << "DSL_TRACE {\"kind\":\"memo_scope_group\",\"stage\":" << stage
		<< ",\"group\":" << group->Id() << ",\"root\":" << (root ? "true" : "false")
		<< ",\"output\":";
	auto *props = group->Pdp();
	if (!group->FScalar() && nullptr != props && props->IsComplete())
	{
		std::ostringstream columns;
		AppendColumns(mp, &columns, CDrvdPropRelational::GetRelationalProperties(props)->GetOutputColumns());
		out << columns.str().c_str();
	}
	else
		out << "null";
	out << ",\"alternatives\":[";
	CGroupProxy proxy(group);
	ULONG physical = 0;
	BOOL first = true;
	for (auto *expr = proxy.PgexprFirst(); nullptr != expr; expr = proxy.PgexprNext(expr))
	{
		if (expr->Pop()->FPhysical())
		{
			++physical;
			continue;
		}
		if (!first) out << ",";
		first = false;
		const COperator *op = expr->Pop();
		out << "{\"id\":" << expr->Id() << ",\"operator\":\"" << op->SzId() << "\"";
		if (const auto *anchor = dynamic_cast<const CLogicalCTEAnchor *>(op))
			out << ",\"cte_id\":" << anchor->Id();
		else if (const auto *consumer = dynamic_cast<const CLogicalCTEConsumer *>(op))
			out << ",\"cte_id\":" << consumer->UlCTEId();
		else if (const auto *producer = dynamic_cast<const CLogicalCTEProducer *>(op))
			out << ",\"cte_id\":" << producer->UlCTEId();
		out << ",\"children\":[";
		for (ULONG port = 0; port < expr->Arity(); ++port)
		{
			if (port) out << ",";
			out << (*expr)[port]->Id();
		}
		out << "]}";
	}
	out << "],\"physical\":" << physical << "}" << std::endl;
}

std::string
CDSLPlanTemplate::SerializeCaptured(CMemoryPool *mp, const CExpression *expr)
{
	GPOS_ASSERT(nullptr != mp && nullptr != expr);
	std::ostringstream out;
	AppendBoundExpression(mp, &out, expr);
	return out.str();
}

std::string
dslplan::TemplateBindings(const CDSLOp *source, const CDSLModel *model)
{
	std::vector<const CDSLSymbol *> symbols;
	SourcePaths paths;
	CollectSourcePaths(source, "r", nullptr, &paths, &symbols);
	return SourceBindings(model->Pmp(), symbols, model, &paths);
}

std::string
CDSLPlanTemplate::MatchedSourceBindings(const CDSLRule *rule, const CDSLModel *model)
{
	GPOS_ASSERT(nullptr != rule && nullptr != model);
	std::vector<const CDSLSymbol *> symbols;
	for (ULONG i = 0; i < rule->PfragSrc()->Pdrgpsym()->Size(); ++i)
		symbols.push_back((*rule->PfragSrc()->Pdrgpsym())[i]);
	SourcePaths paths;
	CollectSourcePaths(rule->PfragSrc()->PopRoot(), "r", rule->Pexprdefs(), &paths);
	return SourceBindings(model->Pmp(), symbols, model, &paths, rule);
}

std::string
CDSLPlanTemplate::ConstructedBindings(const CDSLRule *rule, const CDSLModel *model,
	const CExpression *target, const CDSLTargetInputOriginArray *origins)
{
	GPOS_ASSERT(nullptr != rule && nullptr != model);
	std::vector<const CDSLSymbol *> symbols;
	std::unordered_set<const CDSLSymbol *> seen;
	std::ostringstream definitions;
	BOOL first = true;
	const auto append = [&](const CDSLSymbol *symbol) {
		if (seen.insert(symbol).second) symbols.push_back(symbol);
	};
	for (ULONG i = 0; i < rule->Pexprdefs()->UlDefinitions(); ++i)
	{
		const auto *definition = rule->Pexprdefs()->PdefAt(i);
		if (CDSLExpressionDefinitions::EBuild != definition->Binding()) continue;
		append(definition->PsymOutput());
		if (!first) definitions << ',';
		first = false;
		definitions << "{\"symbol\":" << JsonString(SymbolText(model->Pmp(), definition->PsymOutput()))
			<< ",\"constructor\":" << JsonString(CDSLExpressionDefinitions::SzBindingName(definition->Edslexpr()))
			<< ",\"operands\":[";
		for (ULONG j = 0; j < definition->Arity(); ++j)
		{
			const auto *operand = definition->PsymOperand(j);
			append(operand);
			definitions << (j ? "," : "") << JsonString(SymbolText(model->Pmp(), operand));
		}
		definitions << "]}";
	}
	return "{\"definitions\":[" + definitions.str() + "],\"bindings\":" +
		SourceBindings(model->Pmp(), symbols, model, nullptr) +
		(target && origins ? SharedInputs(model->Pmp(), rule, target, *origins) : "") + '}';
}

std::vector<const CExpression *>
CDSLPlanTemplate::RelationalChildren(const CExpression *expr)
{
	std::vector<const CExpression *> result;
	std::vector<const CExpression *> pending;
	for (ULONG child = expr->Arity(); child > 0; --child)
		pending.push_back((*expr)[child - 1]);
	while (!pending.empty())
	{
		const CExpression *input = pending.back();
		pending.pop_back();
		if (input->Pop()->FLogical())
		{
			result.push_back(input);
			continue;
		}
		for (ULONG child = input->Arity(); child > 0; --child)
			pending.push_back((*input)[child - 1]);
	}
	return result;
}

std::string
CDSLPlanTemplate::ExpressionShape(const CExpression *expr)
{
	std::map<std::string, ULONG> operators;
	std::vector<std::pair<const CExpression *, ULONG>> pending{{expr, 1}};
	ULONG nodes = 0, scalar = 0, patterns = 0, depth = 0;
	while (!pending.empty() && nodes < 4096)
	{
		const auto entry = pending.back();
		const std::string name(entry.first->Pop()->SzId());
		if (16 == operators.size() && operators.end() == operators.find(name))
			break;
		pending.pop_back();
		++operators[name];
		++nodes;
		scalar += entry.first->Pop()->FScalar() ? 1 : 0;
		patterns += entry.first->Pop()->FPattern() ? 1 : 0;
		depth = std::max(depth, entry.second);
		for (ULONG i = entry.first->Arity(); i > 0; --i)
			pending.emplace_back((*entry.first)[i - 1], entry.second + 1);
	}
	std::ostringstream out;
	out << "{\"complete\":" << (pending.empty() ? "true" : "false")
		<< ",\"nodes\":" << nodes << ",\"scalar_nodes\":" << scalar
		<< ",\"pattern_nodes\":" << patterns << ",\"depth\":" << depth
		<< ",\"operators\":{";
	BOOL first = true;
	for (const auto &entry : operators)
	{
		if (!first)
			out << ",";
		first = false;
		out << "\"" << entry.first << "\":" << entry.second;
	}
	out << "}}";
	return out.str();
}

void
CDSLPlanTemplate::AppendScalarContext(std::ostream &out, const COperator *op)
{
	if (const CHAR *kind = ScalarKind(op))
		out << ",\"scalar_kind\":\"" << kind << "\"";
	if (const auto *constant = dynamic_cast<const CScalarConst *>(op))
		ConstantContext(out, constant->GetDatum());
}

std::string
CDSLPlanTemplate::Serialize(CMemoryPool *mp, const CExpression *expr, BOOL *is_complete)
{
	GPOS_ASSERT(nullptr != mp && nullptr != expr);
	std::ostringstream out;
	out << "{\"schema\":\"pgorca.dsl.plan-template.v1\","
		   "\"path_semantics\":\"ordered_relational_children\","
		   "\"view_semantics\":\"dispatcher_candidates_validated_at_slice\","
		   "\"placeholder\":\"Input\",\"nodes\":[";
	std::vector<std::pair<const CExpression *, std::string>> pending{{expr, "r"}};
	BOOL first_node = true;
	BOOL complete = true;
	while (!pending.empty())
	{
		GPOS_CHECK_ABORT;
		const auto current = std::move(pending.back());
		pending.pop_back();
		const CExpression *node = current.first;
		const std::string &path = current.second;
		const auto relational = RelationalChildren(node);
		const auto views = DSLViews(node, relational.empty());
		if (!first_node)
			out << ",";
		first_node = false;
		out << "{\"path\":" << JsonString(path) << ",\"orca_operator\":"
			<< JsonString(node->Pop()->SzId()) << ",\"operator_text\":"
			<< JsonString(OperatorText(mp, node)) << ",\"dsl_views\":[";
		for (ULONG i = 0; i < views.size(); ++i)
		{
			if (i)
				out << ",";
			out << "\"" << views[i] << "\"";
		}
		out << "],\"requires_cut\":" << (views.empty() ? "true" : "false")
			<< ",\"relational_children\":[";
		for (ULONG i = 0; i < relational.size(); ++i)
		{
			if (i)
				out << ",";
			out << "\"" << path << "/" << i << "\"";
		}
		out << "],\"scalar_children\":[";
		BOOL first_scalar = true;
		for (ULONG i = 0; i < node->Arity(); ++i)
		{
			const CExpression *child = (*node)[i];
			if (!child->Pop()->FScalar())
				continue;
			if (!first_scalar)
				out << ",";
			first_scalar = false;
			out << "{\"position\":" << i << ",\"operator\":"
				<< JsonString(child->Pop()->SzId()) << ",\"shape\":"
				<< ExpressionShape(child) << ",\"tree\":[";
			complete &= AppendExpressionTree(mp, &out, child, "s" + std::to_string(i));
			out << "]}";
		}
		out << ']';
		AppendScalarContext(out, node->Pop());
		complete &= AppendColumnFacts(mp, &out, node);
		out << '}';
		for (ULONG i = relational.size(); i > 0; --i)
			pending.emplace_back(relational[i - 1], path + "/" + std::to_string(i - 1));
	}
	// One root scan, not one recursive scan per exported node. Unknown is null;
	// this retained-scope footprint is not a source/transport certificate.
	out << "],\"frame_reads\":";
	CColRefSet *frame = dslproperties::PcrsFrameReads(mp, const_cast<CExpression *>(expr));
	if (nullptr == frame)
		out << "null";
	else
	{
		AppendColumns(mp, &out, frame);
		frame->Release();
	}
	out << ",\"complete\":" << (complete ? "true" : "false") << '}';
	if (is_complete) *is_complete = complete;
	return out.str();
}

std::string
CDSLPlanTemplate::SliceArtifact(
	CMemoryPool *mp, CExpression *expr, const std::string &root_path,
	const std::vector<std::string> &cut_paths, BOOL source_bindings)
{
	std::string dsl, error, bindings;
	const BOOL ok = FSlice(mp, expr, root_path, cut_paths, &dsl, &error,
		source_bindings ? &bindings : nullptr);
	std::ostringstream out;
	out << "{\"schema\":\"pgorca.dsl.plan-slice.v1\",\"root_path\":"
		<< JsonString(root_path) << ",\"cut_paths\":[";
	for (ULONG i = 0; i < cut_paths.size(); ++i)
	{
		if (i)
			out << ",";
		out << JsonString(cut_paths[i]);
	}
	out << "],\"status\":\"" << (ok ? "ok" : "error") << "\",";
	if (ok)
		out << "\"source_template\":" << JsonString(dsl) << ",\"error\":null";
	else
		out << "\"source_template\":null,\"error\":" << JsonString(error);
	if (source_bindings) out << ",\"source_bindings\":" << (ok ? bindings : "null");
	out << '}';
	return out.str();
}
