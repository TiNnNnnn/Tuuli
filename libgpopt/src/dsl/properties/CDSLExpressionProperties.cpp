// Native expression properties shared by DSL matching, checks and construction.
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLIntegerRange.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CConstraintInterval.h"
#include "gpopt/base/CFunctionalDependency.h"
#include "gpopt/base/CKeyCollection.h"
#include "gpopt/base/CDistributionSpecHashed.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/mdcache/CMDAccessor.h"
#include "naucrates/md/IMDScalarOp.h"
#include "gpopt/operators/CExpression.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarArray.h"
#include "gpopt/operators/CScalarArrayCmp.h"
#include "gpopt/operators/CScalarCast.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarFunc.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarNullIf.h"
#include "gpopt/operators/CScalarOp.h"
#include "gpopt/operators/CScalarSortGroupClause.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryQuantified.h"
#include "gpopt/operators/CScalarWindowFunc.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/operators/CPatternTree.h"
#include "gpopt/search/CBinding.h"
#include "gpopt/search/CGroupExpression.h"
#include "naucrates/base/IDatumInt2.h"
#include "naucrates/base/IDatumInt4.h"
#include "naucrates/base/IDatumInt8.h"
#include "naucrates/dxl/gpdb_types.h"
#include "naucrates/md/CMDIdGPDB.h"
#include "naucrates/md/CMDTypeInt2GPDB.h"
#include "naucrates/md/CMDTypeInt4GPDB.h"
#include "naucrates/md/CMDTypeInt8GPDB.h"
#include "naucrates/md/CMDTypeOidGPDB.h"
#include "naucrates/md/IMDFunction.h"

using namespace gpopt;
using namespace gpnaucrates;

namespace gpopt
{
namespace dslproperties
{
BOOL
FOperatorOid(IMDId *mdid, OID oid)
{
	return IMDId::IsValid(mdid) && IMDId::EmdidGeneral == mdid->MdidType() &&
		CMDIdGPDB::CastMdid(mdid)->Oid() == oid;
}

BOOL
FMixedWidthIntegerComparison(IMDId *mdid)
{
	if (!IMDId::IsValid(mdid) || IMDId::EmdidGeneral != mdid->MdidType())
		return false;
	// PostgreSQL compares mixed-width integers after exact widening. These
	// scalar contracts say nothing about grouping or custom key operators.
	switch (CMDIdGPDB::CastMdid(mdid)->Oid())
	{
		case 532: case 534: case 536: case 538: case 540: case 542: // int2, int4
		case 533: case 535: case 537: case 539: case 541: case 543: // int4, int2
		case 1862: case 1863: case 1864: case 1865: case 1866: case 1867: // int2, int8
		case 1868: case 1869: case 1870: case 1871: case 1872: case 1873: // int8, int2
		case 15: case 36: case 37: case 76: case 80: case 82:       // int4, int8
		case 416: case 417: case 418: case 419: case 420: case 430: // int8, int4
			return true;
		default:
			return false;
	}
}

namespace
{
BOOL
FKeyComparisonProvablyErrorFree(IMDId *mdid)
{
	if (!IMDId::IsValid(mdid) || IMDId::EmdidGeneral != mdid->MdidType())
		return false;
	// Strictness alone does not establish error freedom for user-defined comparisons.
	switch (CMDIdGPDB::CastMdid(mdid)->Oid())
	{
		case GPDB_OID_EQ_OP:
		case GPDB_OID_NEQ_OP:
		case GPDB_OID_LT_OP:
		case GPDB_OID_LEQ_OP:
		case GPDB_OID_GT_OP:
		case GPDB_OID_GEQ_OP:
			return true;
		default:
			return CPredicateUtils::FBuiltInComparisonIsVeryStrict(mdid);
	}
}

constexpr OID numeric_eq_op = 1752;

// Catalog equality for stored grouping keys. Total comparisons and their
// grouping support functions do not grant a contract to casts or arithmetic.
BOOL
FStoredGroupingComparisonProvablyErrorFree(const IMDType *type)
{
	IMDId *eq = type->GetMdidForCmpType(IMDType::EcmptEq);
	if (FKeyComparisonProvablyErrorFree(eq)) return true;
	if (IMDId::EmdidGeneral != type->MDId()->MdidType()) return false;
	switch (CMDIdGPDB::CastMdid(type->MDId())->Oid())
	{
		case GPDB_NUMERIC: return FOperatorOid(eq, numeric_eq_op);
		case GPDB_DATE: return FOperatorOid(eq, 1093);
		case GPDB_TIMESTAMP: return FOperatorOid(eq, 2060);
		case GPDB_TIMESTAMPTZ: return FOperatorOid(eq, 1320);
		case GPDB_TIME: return FOperatorOid(eq, 1108);
		case GPDB_TIMETZ: return FOperatorOid(eq, 1550);
		case GPDB_UUID: return FOperatorOid(eq, 2972);
		// Query translation admits stored name columns only under C collation.
		case GPDB_NAME: return FOperatorOid(eq, 93);
		// Polymorphic equality delegates to the element/subtype support functions.
		case GPDB_INT4_ARRAY_TYPE: return FOperatorOid(eq, 1070);
		case GPDB_INT4RANGE: return FOperatorOid(eq, 3882);
		// PostgreSQL groups all NaNs together, and both signs of zero together.
		case GPDB_FLOAT4: return FOperatorOid(eq, 620);
		case GPDB_FLOAT8: return FOperatorOid(eq, 670);
		case GPDB_CASH: return FOperatorOid(eq, 900);  // signed int64, sort only
		case GPDB_SINGLE_CHAR: return FOperatorOid(eq, 92);  // one stored octet
		case GPDB_MACADDR8: return FOperatorOid(eq, 3362);  // eight stored octets
		case GPDB_MACADDR: return FOperatorOid(eq, 1220);  // six stored octets
		case GPDB_INET:
		case GPDB_CIDR: return FOperatorOid(eq, 1201);  // network_eq on both layouts
		// byteacmp compares stored bytes; bit_cmp also compares the exact bit length.
		case GPDB_BYTEA: return FOperatorOid(eq, 1955);
		case GPDB_BIT: return FOperatorOid(eq, 1784);
		case GPDB_VARBIT: return FOperatorOid(eq, 1804);
		default: return false;
	}
}

BOOL
FScalarComparisonProvablyErrorFree(IMDId *mdid)
{
	return FKeyComparisonProvablyErrorFree(mdid) || FMixedWidthIntegerComparison(mdid) ||
		FOperatorOid(mdid, numeric_eq_op);
}

BOOL
FOrderComparisonsProvablyErrorFree(const COrderSpec *order)
{
	for (ULONG i = 0; i < order->UlSortColumns(); ++i)
	{
		const IMDType *type = order->Pcr(i)->RetrieveType();
		IMDId *op = order->GetMdIdSortOp(i);
		// Collatable types and user-defined operators need their own contract.
		switch (type->GetDatumType())
		{
			case IMDType::EtiInt2:
			case IMDType::EtiInt4:
			case IMDType::EtiInt8:
			case IMDType::EtiBool:
			case IMDType::EtiOid:
				break;
			default:
				return false;
		}
		if (!FKeyComparisonProvablyErrorFree(op) ||
			(!op->Equals(type->GetMdidForCmpType(IMDType::EcmptL)) &&
			 !op->Equals(type->GetMdidForCmpType(IMDType::EcmptG)))) return false;
	}
	return true;
}

BOOL
FScalarCastProvablyErrorFree(CExpression *pexpr)
{
	CScalarCast *popCast = CScalarCast::PopConvert(pexpr->Pop());
	if (popCast->IsBinaryCoercible())
	{
		return true;
	}
	if (1 != pexpr->Arity())
	{
		return false;
	}

	IMDId *pmdidSource = CScalar::PopConvert((*pexpr)[0]->Pop())->MdidType();
	IMDId *pmdidTarget = popCast->MdidType();
	IMDId *pmdidFunction = popCast->FuncMdId();
	if (IMDId::EmdidGeneral != pmdidSource->MdidType() ||
		IMDId::EmdidGeneral != pmdidTarget->MdidType() ||
		!IMDId::IsValid(pmdidFunction) ||
		IMDId::EmdidGeneral != pmdidFunction->MdidType())
	{
		return false;
	}
	const OID oidSource = CMDIdGPDB::CastMdid(pmdidSource)->Oid();
	const OID oidTarget = CMDIdGPDB::CastMdid(pmdidTarget)->Oid();
	const OID oidFunction = CMDIdGPDB::CastMdid(pmdidFunction)->Oid();

	// PostgreSQL's signed-integer widening casts are total over their source
	// domains, but an arbitrary function with that signature need not be.
	// Match implementation OIDs from pg_proc.dat as well as the direction.
	return (GPDB_INT2 == oidSource && GPDB_INT4 == oidTarget &&
			313 == oidFunction /*i2toi4*/) ||
		(GPDB_INT2 == oidSource && GPDB_INT8 == oidTarget &&
			754 == oidFunction /*int28*/) ||
		(GPDB_INT4 == oidSource && GPDB_INT8 == oidTarget &&
			481 == oidFunction /*int48*/);
}

BOOL
FStringLengthCoercionProvablyErrorFree(CExpression *expr)
{
	if (3 != expr->Arity() || !CUtils::FScalarConstTrue((*expr)[2]) ||
		COperator::EopScalarConst != (*expr)[1]->Pop()->Eopid() ||
		!(*expr)[0]->Pop()->FScalar()) return false;
	const auto *func = CScalarFunc::PopConvert(expr->Pop());
	IMDId *id = func->FuncMdId();
	IMDId *result = func->MdidType();
	IMDId *input = CScalar::PopConvert((*expr)[0]->Pop())->MdidType();
	if (!IMDId::IsValid(id) || IMDId::EmdidGeneral != id->MdidType() ||
		!IMDId::IsValid(result) || IMDId::EmdidGeneral != result->MdidType() ||
		!IMDId::IsValid(input) || !input->Equals(result)) return false;
	const OID oid = CMDIdGPDB::CastMdid(id)->Oid();
	const OID type = CMDIdGPDB::CastMdid(result)->Oid();
	if (!((668 == oid && GPDB_CHAR == type) ||
		  (669 == oid && GPDB_VARCHAR == type))) return false;
	auto *datum = CScalarConst::PopConvert((*expr)[1]->Pop())->GetDatum();
	if (datum->IsNull() || IMDType::EtiInt4 != datum->GetDatumType()) return false;
	const INT typmod = dynamic_cast<const IDatumInt4 *>(datum)->Value();
	// varchar.c truncates explicit casts; implicit casts may error. Keep the
	// declared-size domain from PostgreSQL's MaxAttrSize plus VARHDRSZ.
	return 4 <= typmod && typmod <= 10 * 1024 * 1024 + 4;
}

BOOL
FAggFuncProvablyErrorFree(CScalarAggFunc *popAgg)
{
	// COUNT is not unconditionally total: PostgreSQL's int8inc transition
	// reports bigint overflow. MIN/MAX below only select an existing value.
	IMDId *pmdid = popAgg->MDId();
	if (IMDId::EmdidGeneral != pmdid->MdidType())
	{
		return false;
	}
	const OID oid = CMDIdGPDB::CastMdid(pmdid)->Oid();
	switch (oid)
	{
		case GPDB_INT2_AGG_MIN:
		case GPDB_INT2_AGG_MAX:
		case GPDB_INT4_AGG_MIN:
		case GPDB_INT4_AGG_MAX:
		case GPDB_INT8_AGG_MIN:
		case GPDB_INT8_AGG_MAX:
			return true;
		default:
			return false;
	}
}

BOOL
FWindowFuncProvablyErrorFree(CScalarWindowFunc *popWindow)
{
	if (!popWindow->FAgg() ||
		IMDId::EmdidGeneral != popWindow->FuncMdId()->MdidType())
	{
		return false;
	}
	const OID oid = CMDIdGPDB::CastMdid(popWindow->FuncMdId())->Oid();
	switch (oid)
	{
		case GPDB_INT2_AGG_MIN:
		case GPDB_INT2_AGG_MAX:
		case GPDB_INT4_AGG_MIN:
		case GPDB_INT4_AGG_MAX:
		case GPDB_INT8_AGG_MIN:
		case GPDB_INT8_AGG_MAX:
			return true;
		default:
			return false;
	}
}

BOOL
FSelectionChainRejectsNull(CMemoryPool *mp, CExpression *pexpr,
						   const CColRef *pcr)
{
	// Only inspect Selects above the bound relation. Descending through an
	// arbitrary relational child is unsafe: a lower Select may reject NULL, but
	// a parent outer join can null-extend that same column again.
	CExpression *pexprCurrent = pexpr;
	while (COperator::EopLogicalSelect == pexprCurrent->Pop()->Eopid() &&
		   2 == pexprCurrent->Arity())
	{
		CExpression *pexprPred = (*pexprCurrent)[1];
		if (pexprPred->DeriveUsedColumns()->FMember(pcr))
		{
			CColRefSet *pcrs = GPOS_NEW(mp) CColRefSet(mp);
			pcrs->Include(const_cast<CColRef *>(pcr));
			BOOL fRejects =
				CPredicateUtils::FNullRejecting(mp, pexprPred, pcrs);
			pcrs->Release();
			if (fRejects)
			{
				return true;
			}
		}
		pexprCurrent = (*pexprCurrent)[0];
	}
	return false;
}

}  // namespace

// A global fixed slice can change row identities without changing row count.
// Its input still needs the full demand and repeatability checks.
BOOL
FCardinalityInputProvablySafe(CExpression *expr, BOOL deterministic)
{
	while (COperator::EopLogicalLimit == expr->Pop()->Eopid())
	{
		CDSLMatchView::SOrderLimit view{};
		if (!CDSLMatchView::FOrderLimit(expr, &view)) return false;
		if (!view.m_pos->IsEmpty()) break;
		LINT bound;
		if (!FNonnegativeLimitBound(view.m_pexprOffset, &bound) ||
			(CLogicalLimit::PopConvert(expr->Pop())->FHasCount() &&
			 !FNonnegativeLimitBound(view.m_pexprCount, &bound))) return false;
		expr = view.m_pexprChild;
	}
	return FRelationalTreeProvablyErrorFree(expr, deterministic);
}

BOOL
FExistenceInputProvablySafe(CExpression *expr, BOOL deterministic)
{
	// Only EXISTS can ignore leading unused SELECT items.
	return FCardinalityInputProvablySafe(CDSLExprListUtils::PexprExistentialInput(expr), deterministic);
}

BOOL
FBytewiseJsonbGrouping(const IMDType *type)
{
	IMDId *id = type->MDId();
	if (!FOperatorOid(id, 3802) ||
		!FOperatorOid(type->GetMdidForCmpType(IMDType::EcmptEq), 3240) ||
		nullptr == ITask::Self()) return false;
	auto *context = COptCtxt::PoctxtFromTLS();
	return nullptr != context && context->Pmda()->FDefaultCollationIsBytewise(id->Sysid());
}

OID
GroupingComparisonDomain(const IMDType *type)
{
	IMDId *id = type->MDId();
	// These two built-in types already have an unconditional stored-value
	// contract. Their snapshots do not need a contextual component witness.
	if (FOperatorOid(id, GPDB_INT4_ARRAY_TYPE) || FOperatorOid(id, GPDB_INT4RANGE))
		return 0;
	IMDId *eq = type->GetMdidForCmpType(IMDType::EcmptEq);
	if (IMDId::EmdidGeneral != id->MdidType() || nullptr == ITask::Self() ||
		!IMDId::IsValid(eq) || IMDId::EmdidGeneral != eq->MdidType()) return 0;
	const OID eq_oid = CMDIdGPDB::CastMdid(eq)->Oid();
	if (eq_oid != 1070 && eq_oid != 3882 && eq_oid != 2860 && eq_oid != 3516 &&
		(CMDIdGPDB::CastMdid(id)->Oid() < 16384 || eq_oid < 16384)) return 0;
	auto *ctx = COptCtxt::PoctxtFromTLS();
	return nullptr == ctx ? 0 : ctx->Pmda()->GroupingComparisonDomain(id->Sysid(),
		CMDIdGPDB::CastMdid(id)->Oid(), CMDIdGPDB::CastMdid(eq)->Oid());
}

BOOL
FGroupingIdentifiesInputRow(CMemoryPool *mp, CExpression *input, const CColRefArray *grouping)
{
	if (input->DeriveMaxCard().Ull() <= 1) return true;
	const CKeyCollection *keys = input->DeriveKeyCollection();
	if (nullptr == keys) return false;
	CAutoRef<CColRefSet> nonnull(GPOS_NEW(mp) CColRefSet(mp, grouping));
	nonnull->Intersection(input->DeriveNotNullColumns());
	return keys->FKey(nonnull.Value(), false);
}

// Joins can repeat a stored field. A non-null key from the same scan
// guarantees every copy in the group has the identical representation.
static BOOL
FGroupingIdentifiesStoredRow(CMemoryPool *mp, CExpression *input,
	const CColRefArray *grouping, const CColRef *column)
{
	switch (input->Pop()->Eopid())
	{
		case COperator::EopLogicalGet:
			return input->DeriveOutputColumns()->FMember(column) &&
				FGroupingIdentifiesInputRow(mp, input, grouping);
		case COperator::EopLogicalSelect:
		case COperator::EopLogicalProject:
			return 2 == input->Arity() &&
				FGroupingIdentifiesStoredRow(mp, (*input)[0], grouping, column);
		case COperator::EopLogicalInnerJoin:
			return 3 == input->Arity() &&
				(FGroupingIdentifiesStoredRow(mp, (*input)[0], grouping, column) ||
				 FGroupingIdentifiesStoredRow(mp, (*input)[1], grouping, column));
		default:
			return false;
	}
}

static BOOL
FGroupingKeysProvablyErrorFree(const CLogicalGbAgg *agg, CMemoryPool *mp = nullptr,
	CExpression *input = nullptr)
{
	const CColRefArray *keys = agg->Pdrgpcr();
	if (nullptr == keys) return false;
	for (ULONG i = 0; i < keys->Size(); ++i)
	{
		const CColRef *col = (*keys)[i];
		const IMDType *type = col->RetrieveType();
		if (FStoredGroupingComparisonProvablyErrorFree(type)) continue;
		if (nullptr == input || !input->Pop()->FLogical()) return false;
		// A SQL equality class can contain several observable representations.
		IMDId *id = type->MDId();
		IMDId *eq = type->GetMdidForCmpType(IMDType::EcmptEq);
		const BOOL interval = FOperatorOid(id, GPDB_INTERVAL) && FOperatorOid(eq, 1330);
		if (!interval && !FBytewiseJsonbGrouping(type) && 0 == GroupingComparisonDomain(type)) return false;
		if (!FGroupingIdentifiesInputRow(mp, input, keys) &&
			!FGroupingIdentifiesStoredRow(mp, input, keys, col)) return false;
	}
	return true;
}

BOOL
FGroupingKeysSafeForRewrite(CMemoryPool *mp, CExpression *group)
{
	if (2 != group->Arity()) return false;
	const auto *agg = CLogicalGbAgg::PopConvert(group->Pop());
	// Deduplicate and partial stages can use different physical grouping keys.
	if (COperator::EopLogicalGbAgg != agg->Eopid() || !agg->FGlobal())
		return FGroupingKeysProvablyErrorFree(agg);
	return FGroupingKeysProvablyErrorFree(agg, mp, (*group)[0]);
}

BOOL
FRankBounded(CExpression *input, const CColRefArray *partition)
{
	if (UllRowBound(input) <= static_cast<ULLONG>(lint_max)) return true;

	// ROW_NUMBER restarts at one when the partition includes the full DISTINCT key.
	if (!input || !partition || COperator::EopLogicalGbAgg != input->Pop()->Eopid() ||
		input->Arity() != 2 || COperator::EopScalarProjectList != (*input)[1]->Pop()->Eopid() ||
		(*input)[1]->Arity()) return false;
	const auto *agg = CLogicalGbAgg::PopConvert(input->Pop());
	if (!agg->FGlobal() || agg->FGeneratesDuplicates()) return false;
	for (ULONG i = 0; i < agg->Pdrgpcr()->Size(); ++i)
	{
		auto *key = (*agg->Pdrgpcr())[i];
		if (partition->IndexOf(key) == gpos::ulong_max ||
			!FKeyComparisonProvablyErrorFree(key->RetrieveType()->GetMdidForCmpType(IMDType::EcmptEq)))
			return false;
	}
	return FQueryDemandInsensitive(input);
}

BOOL
FAtMostOneDistinctGroup(CMemoryPool *mp, CExpression *right)
{
	if (COperator::EopLogicalGbAgg != right->Pop()->Eopid() || right->Arity() != 2)
		return false;
	const auto *agg = CLogicalGbAgg::PopConvert(right->Pop());
	if (!agg->FGlobal() || agg->FGeneratesDuplicates() || (*right)[1]->Arity() != 0 ||
		!FGroupingKeysSafeForRewrite(mp, right))
		return false;
	// Grouping cannot split a single input row into multiple groups.
	if ((*right)[0]->DeriveMaxCard().Ull() <= 1) return true;
	// DISTINCT has at most one group when every input key is fixed (including NULL).
	CConstraint *constraint = (*right)[0]->DerivePropertyConstraint()->Pcnstr();
	if (nullptr == constraint) return false;
	for (ULONG i = 0; i < agg->Pdrgpcr()->Size(); ++i)
	{
		const CColRef *key = (*agg->Pdrgpcr())[i];
		CConstraint *column = constraint->Pcnstr(mp, key);
		BOOL fixed = CPredicateUtils::FConstColumn(column, key);
		CRefCount::SafeRelease(column);
		if (!fixed) return false;
	}
	return true;
}

static BOOL
FIntegerDatum(IDatum *datum, LINT *value)
{
	if (!datum || datum->IsNull()) return false;
	switch (datum->GetDatumType())
	{
		case IMDType::EtiInt2: *value = dynamic_cast<IDatumInt2 *>(datum)->Value(); return true;
		case IMDType::EtiInt4: *value = dynamic_cast<IDatumInt4 *>(datum)->Value(); return true;
		case IMDType::EtiInt8: *value = dynamic_cast<IDatumInt8 *>(datum)->Value(); return true;
		default: return false;
	}
}

static BOOL
FIntegerConstant(CExpression *expr, LINT *value)
{
	return expr && COperator::EopScalarConst == expr->Pop()->Eopid() &&
		FIntegerDatum(CScalarConst::PopConvert(expr->Pop())->GetDatum(), value);
}

// Use storage constraints only. A filter may run after the expression being checked.
bool
SIntegerRange::NarrowFromScan(CExpression *input, const CColRef *key)
{
	if (!input || COperator::EopLogicalGet != input->Pop()->Eopid()) return false;
	CConstraint *domain = input->DerivePropertyConstraint()->Pcnstr();
	if (!domain) return false;
	CAutoRef<CConstraint> column(domain->Pcnstr(COptCtxt::PoctxtFromTLS()->Pmp(), key));
	const auto *interval = dynamic_cast<const CConstraintInterval *>(column.Value());
	if (!interval || interval->Pcr() != key) return false;
	const auto *ranges = interval->Pdrgprng();
	if (!ranges->Size()) return false;
	// Integer intervals are discrete. Keep gaps, but exclude the two open endpoints.
	const auto *first = (*ranges)[0];
	const auto *last = (*ranges)[ranges->Size() - 1];
	auto bounds = *this;
	LINT value;
	if (FIntegerDatum(first->PdatumLeft(), &value))
	{
		if (CRange::EriExcluded == first->EriLeft() && __builtin_add_overflow(value, 1, &value))
			return false;
		bounds.lo = std::max(bounds.lo, value);
	}
	if (FIntegerDatum(last->PdatumRight(), &value))
	{
		if (CRange::EriExcluded == last->EriRight() && __builtin_sub_overflow(value, 1, &value))
			return false;
		bounds.hi = std::min(bounds.hi, value);
	}
	if (bounds.lo > bounds.hi || (lo == bounds.lo && hi == bounds.hi)) return false;
	*this = bounds;
	return true;
}

BOOL
FScalarSubplanMayReturnMany(CMemoryPool *mp, CExpression *input)
{
	return input->DeriveMaxCard().Ull() > 1 && !FAtMostOneDistinctGroup(mp, input);
}

BOOL
FNonnegativeLimitBound(CExpression *expr, LINT *bound)
{
	if (nullptr == expr) return false;
	while (COperator::EopScalarCast == expr->Pop()->Eopid())
	{
		if (1 != expr->Arity() || !FScalarCastProvablyErrorFree(expr)) return false;
		// A binary relabel can be total without preserving the integer value.
		if (bound && CScalarCast::PopConvert(expr->Pop())->IsBinaryCoercible() &&
			!CScalar::PopConvert(expr->Pop())->MdidType()->Equals(
				CScalar::PopConvert((*expr)[0]->Pop())->MdidType())) return false;
		expr = (*expr)[0];
	}
	LINT value;
	if (!FIntegerConstant(expr, &value) || value < 0) return false;
	if (bound) *bound = value;
	return true;
}

static BOOL FScalarErrorFree(CExpression *pexpr, const CMaxCard &aggregateInput,
	CExpression *groupInput, SIntegerRange *range = nullptr);

static BOOL
FIntegerArithmeticSafe(CExpression *expr, const CMaxCard &aggregateInput,
	CExpression *groupInput, SIntegerRange *range)
{
	if (2 != expr->Arity() || !(*expr)[0]->Pop()->FScalar() || !(*expr)[1]->Pop()->FScalar())
		return false;
	const BOOL isOperator = COperator::EopScalarOp == expr->Pop()->Eopid();
	IMDId *head = isOperator ? CScalarOp::PopConvert(expr->Pop())->MdIdOp()
							: CScalarFunc::PopConvert(expr->Pop())->FuncMdId();
	if (!IMDId::IsValid(head) || IMDId::EmdidGeneral != head->MdidType()) return false;
	const OID id = CMDIdGPDB::CastMdid(head)->Oid();

	// pg_operator and pg_proc identities in +, -, *, /, %, mod order.
	static constexpr struct
	{
		OID left, right, result;
		OID operators[5], functions[6];
	} signatures[] = {
		{GPDB_INT2, GPDB_INT2, GPDB_INT2, {550,554,526,527,529}, {176,180,152,153,155,940}},
		{GPDB_INT4, GPDB_INT4, GPDB_INT4, {551,555,514,528,530}, {177,181,141,154,156,941}},
		{GPDB_INT8, GPDB_INT8, GPDB_INT8, {684,685,686,687,439}, {463,464,465,466,945,947}},
		{GPDB_INT2, GPDB_INT4, GPDB_INT4, {552,556,544,546}, {178,182,170,172}},
		{GPDB_INT4, GPDB_INT2, GPDB_INT4, {553,557,545,547}, {179,183,171,173}},
		{GPDB_INT2, GPDB_INT8, GPDB_INT8, {822,823,824,825}, {841,942,943,948}},
		{GPDB_INT8, GPDB_INT2, GPDB_INT8, {818,819,820,821}, {837,838,839,840}},
		{GPDB_INT8, GPDB_INT4, GPDB_INT8, {688,689,690,691}, {1274,1275,1276,1277}},
		{GPDB_INT4, GPDB_INT8, GPDB_INT8, {692,693,694,695}, {1278,1279,1280,1281}},
	};
	for (const auto &sig : signatures)
	{
		if (!FOperatorOid(CScalar::PopConvert((*expr)[0]->Pop())->MdidType(), sig.left) ||
			!FOperatorOid(CScalar::PopConvert((*expr)[1]->Pop())->MdidType(), sig.right) ||
			!FOperatorOid(CScalar::PopConvert(expr->Pop())->MdidType(), sig.result))
			continue;
		const auto *ids = isOperator ? sig.operators : sig.functions;
		for (ULONG i = 0; i < (isOperator ? 5u : 6u); ++i)
		{
			if (!ids[i] || ids[i] != id) continue;
			SIntegerRange left = SIntegerRange::Domain(sig.left);
			SIntegerRange right = SIntegerRange::Domain(sig.right);
			SIntegerRange result;
			const auto domain = SIntegerRange::Domain(sig.result);
			// Validate both operands even when the enclosing result is constant.
			if (!FScalarErrorFree((*expr)[0], aggregateInput, groupInput, &left) ||
				!FScalarErrorFree((*expr)[1], aggregateInput, groupInput, &right) ||
				!result.Apply("+-*/%%"[i], left, right) ||
				result.lo < domain.lo || result.hi > domain.hi)
				return false;
			if (range) *range = result;
			return true;
		}
	}
	return false;
}

// Polymorphic equality delegates to the concrete type's catalog support functions.
static BOOL
FCatalogKeyEquality(CExpression *expr, IMDId *op)
{
	if (2 != expr->Arity() ||
		COperator::EopScalarIdent != (*expr)[0]->Pop()->Eopid() ||
		COperator::EopScalarIdent != (*expr)[1]->Pop()->Eopid())
		return false;
	const IMDType *left = CScalarIdent::PopConvert((*expr)[0]->Pop())->Pcr()->RetrieveType();
	const IMDType *right = CScalarIdent::PopConvert((*expr)[1]->Pop())->Pcr()->RetrieveType();
	return left->MDId()->Equals(right->MDId()) &&
		op->Equals(left->GetMdidForCmpType(IMDType::EcmptEq)) &&
		0 != GroupingComparisonDomain(left);
}

static BOOL
FScalarErrorFree(CExpression *pexpr, const CMaxCard &aggregateInput,
	CExpression *groupInput, SIntegerRange *range)
{
	GPOS_CHECK_STACK_SIZE;
	// An opaque memo leaf may hide operands that throw or have side effects.
	if (pexpr->Pgexpr() && pexpr->Arity() != pexpr->Pgexpr()->Arity()) return false;
	switch (pexpr->Pop()->Eopid())
	{
		case COperator::EopScalarIdent:
			if (range) range->NarrowFromScan(groupInput, CScalarIdent::PopConvert(pexpr->Pop())->Pcr());
			return true;
		case COperator::EopScalarConst:
		{
			LINT value;
			if (range && FIntegerConstant(pexpr, &value)) *range = {value, value};
			return true;
		}
		case COperator::EopScalarSubquery:
		{
			const auto *subquery = CScalarSubquery::PopConvert(pexpr->Pop());
			// Empty input yields NULL; a singleton yields its selected value.
			// A wrapper's one-row bound alone does not establish totality:
			// recurse so an Assert on a multirow child still fails the audit.
			return 1 == pexpr->Arity() &&
				!subquery->FGeneratedByExist() && !subquery->FGeneratedByQuantified() &&
				CDSLMatchView::FSelectedSubqueryInput((*pexpr)[0], subquery->Pcr()) &&
				(*pexpr)[0]->DeriveMaxCard().Ull() <= 1 &&
				FRelationalTreeProvablyErrorFree((*pexpr)[0]);
		}
		case COperator::EopScalarSubqueryExists:
		case COperator::EopScalarSubqueryNotExists:
			return 1 == pexpr->Arity() && (*pexpr)[0]->Pop()->FLogical() &&
				FExistenceInputProvablySafe((*pexpr)[0]);
		case COperator::EopScalarSubqueryAny:
		case COperator::EopScalarSubqueryAll:
			// Quantifiers add no cardinality assertion. Audit both the query
			// and scalar argument, not just the comparison's function metadata.
			return 2 == pexpr->Arity() && (*pexpr)[0]->Pop()->FLogical() &&
				(*pexpr)[1]->Pop()->FScalar() &&
				FScalarComparisonProvablyErrorFree(
					CScalarSubqueryQuantified::PopConvert(pexpr->Pop())->MdIdOp()) &&
				FRelationalTreeProvablyErrorFree((*pexpr)[0]) &&
				FScalarTreeProvablyErrorFree((*pexpr)[1]);
		case COperator::EopScalarCmp:
		case COperator::EopScalarIsDistinctFrom:
		{
			IMDId *op = static_cast<CScalarCmp *>(pexpr->Pop())->MdIdOp();
			if (!FScalarComparisonProvablyErrorFree(op) && !FCatalogKeyEquality(pexpr, op))
				return false;
			break;
		}
		case COperator::EopScalarArrayCmp:
			if (2 != pexpr->Arity() || !FScalarComparisonProvablyErrorFree(
					CScalarArrayCmp::PopConvert(pexpr->Pop())->MdIdOp()))
				return false;
			break;
		case COperator::EopScalarArray:
			// Flat arrays add no shape errors; nested arrays may have unequal dimensions.
			if (CScalarArray::PopConvert(pexpr->Pop())->FMultiDimensional()) return false;
			break;
		case COperator::EopScalarNullIf:
			// NULL handling is total, but the underlying comparison need not
			// be. Reuse the same built-in whitelist and check both operands.
			if (!FScalarComparisonProvablyErrorFree(
					CScalarNullIf::PopConvert(pexpr->Pop())->MdIdOp()))
			{
				return false;
			}
			break;
		case COperator::EopScalarCast:
			// Binary coercions and explicitly whitelisted widening casts are total.
			// Parsing or narrowing casts can still fail and remain rejected.
			if (!FScalarCastProvablyErrorFree(pexpr))
			{
				return false;
			}
			if (range && !CScalarCast::PopConvert(pexpr->Pop())->IsBinaryCoercible())
			{
				// Only whitelisted integer widening casts preserve these bounds.
				auto *input = CScalar::PopConvert((*pexpr)[0]->Pop());
				*range = SIntegerRange::Domain(CMDIdGPDB::CastMdid(input->MdidType())->Oid());
				return FScalarErrorFree((*pexpr)[0], aggregateInput, groupInput, range);
			}
			break;
		case COperator::EopScalarFunc:
			if (FStringLengthCoercionProvablyErrorFree(pexpr)) break;
			[[fallthrough]];
		case COperator::EopScalarOp:
			return FIntegerArithmeticSafe(pexpr, aggregateInput, groupInput, range);
		case COperator::EopScalarAggFunc:
		{
			// A total transition alone does not establish safety of DISTINCT.
			// Audit its comparison metadata too; ordered/direct arguments and
			// split states remain outside this contract.
			CScalarAggFunc *popAgg =
				CScalarAggFunc::PopConvert(pexpr->Pop());
			// This bound belongs to this aggregate's actual relational input,
			// never to an arbitrary invocation of a captured function symbol.
			// For ordinary COUNT, every transition state is in [0, input rows].
			const BOOL boundedCount = (popAgg->FCountStar() || popAgg->FCountAny()) &&
				((aggregateInput.Ull() != GPOPT_MAX_CARD &&
				  aggregateInput.Ull() <= static_cast<ULLONG>(gpos::lint_max)) ||
				 UllRowBound(groupInput) <= static_cast<ULLONG>(gpos::lint_max));
			const BOOL selectingInteger = FAggFuncProvablyErrorFree(popAgg);
			const BOOL distinctCount = popAgg->FCountAny() && popAgg->IsDistinct();
			if (!popAgg->FGlobal() || popAgg->FSplit() ||
				popAgg->AggKind() != EaggfunckindNormal ||
				(!boundedCount && !selectingInteger && !distinctCount) ||
				EaggfuncIndexSentinel != pexpr->Arity())
			{
				return false;
			}
			// Native MIN/MAX preprocessing clears IsDistinct but keeps this
			// slot. Validate that dormant metadata as well as an active clause.
			const BOOL hasDistinctClause =
				(*pexpr)[EaggfuncIndexDistinct]->Arity() != 0;
			if ((popAgg->IsDistinct() || hasDistinctClause) &&
				!selectingInteger && !popAgg->FCountAny())
			{
				return false;
			}
			for (ULONG i = 0; i < pexpr->Arity(); ++i)
			{
				if (COperator::EopScalarValuesList != (*pexpr)[i]->Pop()->Eopid() ||
					(*pexpr)[i]->Arity() !=
						((i == EaggfuncIndexArgs && !popAgg->FCountStar()) ||
						 (i == EaggfuncIndexDistinct &&
						  (popAgg->IsDistinct() || hasDistinctClause)) ? 1U : 0U))
				{
					return false;
				}
			}
			if (hasDistinctClause)
			{
				CExpression *argument = (*(*pexpr)[EaggfuncIndexArgs])[0];
				CExpression *clause = (*(*pexpr)[EaggfuncIndexDistinct])[0];
				if (!argument->Pop()->FScalar() || clause->Arity() != 0 ||
					clause->Pop()->Eopid() != COperator::EopScalarSortGroupClause)
				{
					return false;
				}
				IMDId *typeId = CScalar::PopConvert(argument->Pop())->MdidType();
				// Only built-in integer DISTINCT callbacks have been audited here.
				if (!IMDId::IsValid(typeId) ||
					typeId->MdidType() != IMDId::EmdidGeneral)
				{
					return false;
				}
				const OID typeOid = CMDIdGPDB::CastMdid(typeId)->Oid();
				if (typeOid != GPDB_INT2 && typeOid != GPDB_INT4 && typeOid != GPDB_INT8)
				{
					return false;
				}
				// At most 2^32 different non-NULL int2/int4 values can increment COUNT.
				if (distinctCount && !boundedCount && typeOid == GPDB_INT8)
				{
					return false;
				}
				const IMDType *type =
					COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(typeId);
				if (selectingInteger
					? !popAgg->IsMinMax(type) || !popAgg->MdidType()->Equals(typeId)
					: !popAgg->MdidType()->Equals(&CMDIdGPDB::m_mdid_int8))
				{
					return false;
				}
				const auto *sort = CScalarSortGroupClause::PopConvert(clause->Pop());
				const auto *eq = type->GetMdidForCmpType(IMDType::EcmptEq);
				const auto *lt = type->GetMdidForCmpType(IMDType::EcmptL);
				const auto *gt = type->GetMdidForCmpType(IMDType::EcmptG);
				if (sort->Index() != 0 ||
					sort->EqOp() != static_cast<INT>(CMDIdGPDB::CastMdid(eq)->Oid()) ||
					(sort->SortOp() != static_cast<INT>(CMDIdGPDB::CastMdid(lt)->Oid()) &&
					 sort->SortOp() != static_cast<INT>(CMDIdGPDB::CastMdid(gt)->Oid())))
				{
					return false;
				}
			}
			return FScalarErrorFree((*pexpr)[EaggfuncIndexArgs], aggregateInput, groupInput);
		}
		case COperator::EopScalarWindowFunc:
			if (!FWindowFuncProvablyErrorFree(
					CScalarWindowFunc::PopConvert(pexpr->Pop())))
			{
				return false;
			}
			break;
		case COperator::EopScalarIf:
		case COperator::EopScalarCoalesce:
		{
			if (!range) break;
			const BOOL conditional = pexpr->Pop()->Eopid() == COperator::EopScalarIf;
			if (!pexpr->Arity() || (conditional && (pexpr->Arity() != 3 ||
				!FScalarErrorFree((*pexpr)[0], aggregateInput, groupInput)))) return false;

			// Check every alternative against the original domain before merging bounds.
			SIntegerRange result{gpos::lint_max, gpos::lint_min};
			for (ULONG i = conditional ? 1 : 0; i < pexpr->Arity(); ++i)
			{
				auto branch = *range;
				if (!FScalarErrorFree((*pexpr)[i], aggregateInput, groupInput, &branch)) return false;
				result.lo = std::min(result.lo, branch.lo);
				result.hi = std::max(result.hi, branch.hi);
			}
			*range = result;
			return true;
		}
		case COperator::EopScalarNullTest:
		case COperator::EopScalarBooleanTest:
		case COperator::EopScalarBoolOp:
		case COperator::EopScalarValuesList:
		case COperator::EopScalarProjectElement:
		case COperator::EopScalarProjectList:
			break;
		default:
			// Function/operator error behavior is not represented in the current
			// ORCA scalar metadata. Reject unknown shapes instead of assuming that
			// evaluation can be duplicated, removed, or reordered.
			return false;
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		if (!FScalarErrorFree((*pexpr)[ul], aggregateInput, groupInput))
		{
			return false;
		}
	}
	return true;
}

// GetScCmpMdid prefers the type's equality. Leave casts and polymorphic
// signatures to the fully constructed scalar.
BOOL
FDirectEqualityErrorFree(const CColRefArray *left, const CColRefArray *right)
{
	if (!left || !right || !left->Size() || left->Size() != right->Size()) return false;
	auto *md = COptCtxt::PoctxtFromTLS()->Pmda();
	for (ULONG i = 0; i < left->Size(); ++i)
	{
		auto *type = (*left)[i]->RetrieveType()->MDId();
		if (!type->Equals((*right)[i]->RetrieveType()->MDId())) return false;
		const auto *key = md->RetrieveType(type);
		if (!FStoredGroupingComparisonProvablyErrorFree(key)) return false;
		auto *eq = key->GetMdidForCmpType(IMDType::EcmptEq);
		const auto *op = md->RetrieveScOp(eq);
		if (!type->Equals(op->GetLeftMdid()) || !type->Equals(op->GetRightMdid()))
			return false;
	}
	return true;
}

BOOL
FScalarTreeProvablyErrorFree(CExpression *pexpr, const CMaxCard &aggregateInput)
{
	return FScalarErrorFree(pexpr, aggregateInput, nullptr);
}

BOOL
FAggregateTreeProvablyErrorFree(CExpression *pexpr, CExpression *inputBound)
{
	return FScalarErrorFree(pexpr, inputBound->DeriveMaxCard(), inputBound) &&
		FDeferredColumnsProvablySafe(inputBound, pexpr->DeriveUsedColumns(), false);
}

BOOL
FWindowSpecProvablyErrorFree(CExpression *expr)
{
	if (!expr || COperator::EopLogicalSequenceProject != expr->Pop()->Eopid() ||
		2 != expr->Arity() || !(*expr)[0]->Pop()->FLogical() ||
		COperator::EopScalarProjectList != (*expr)[1]->Pop()->Eopid()) return false;
	const auto *window = CLogicalSequenceProject::PopConvert(expr->Pop());
	if (COperator::EsptypeGlobalOneStep != window->Pspt()) return false;
	for (ULONG i = 0; i < window->Pdrgpos()->Size(); ++i)
		if (!FOrderComparisonsProvablyErrorFree((*window->Pdrgpos())[i])) return false;
	// Filtering out a partition may skip a failing offset or RANGE support call.
	for (ULONG i = 0; i < window->Pdrgpwf()->Size(); ++i)
	{
		auto *frame = (*window->Pdrgpwf())[i];
		if (CWindowFrame::IsEmpty(frame)) continue;
		for (auto *offset : {frame->PexprLeading(), frame->PexprTrailing()})
			if (offset && (frame->Efs() != CWindowFrame::EfsRows ||
						   !FNonnegativeLimitBound(offset))) return false;
	}
	CDistributionSpec *partition = window->Pds();
	if (CDistributionSpec::EdtHashed == partition->Edt())
	{
		const CExpressionArray *keys =
			CDistributionSpecHashed::PdsConvert(partition)->Pdrgpexpr();
		for (ULONG i = 0; i < keys->Size(); ++i)
		{
			if (COperator::EopScalarIdent != (*keys)[i]->Pop()->Eopid()) return false;
			IMDId *equality = CScalarIdent::PopConvert((*keys)[i]->Pop())->Pcr()
				->RetrieveType()->GetMdidForCmpType(IMDType::EcmptEq);
			if (!IMDId::IsValid(equality) || IMDId::EmdidGeneral != equality->MdidType() ||
				!FKeyComparisonProvablyErrorFree(equality)) return false;
		}
	}
	else if (CDistributionSpec::EdtSingleton != partition->Edt()) return false;
	return true;
}

static BOOL
FRowExpressionSafe(CExpression *scalar, CExpression *input, BOOL deterministic)
{
	return scalar->Pop()->FScalar() && FScalarErrorFree(scalar, CMaxCard(), input) &&
		(!deterministic || FScalarTreeProvablyDeterministic(scalar));
}

// RANK and DENSE_RANK assign one value per peer group, independent of the
// frame and the order within ties. ROW_NUMBER does not have this property.
static BOOL
FPeerRankingList(CExpression *list)
{
	if (!list->Arity() || (list->Pgexpr() && list->Arity() != list->Pgexpr()->Arity()))
		return false;
	for (ULONG i = 0; i < list->Arity(); ++i)
	{
		auto *item = (*list)[i];
		if (item->Pop()->Eopid() != COperator::EopScalarProjectElement || item->Arity() != 1)
			return false;
		auto *call = (*item)[0];
		if (call->Pop()->Eopid() != COperator::EopScalarWindowFunc || call->Arity()) return false;
		auto *func = CScalarWindowFunc::PopConvert(call->Pop());
		if (func->Ews() != CScalarWindowFunc::EwsImmediate || func->FAgg() ||
			func->IsDistinct() || func->IsStarArg() || func->IsSimpleAgg() || func->GetNullTreatment() ||
			!func->MdidType()->Equals(&CMDIdGPDB::m_mdid_int8) ||
			(!FOperatorOid(func->FuncMdId(), 3101) && !FOperatorOid(func->FuncMdId(), 3102)))
			return false;
	}
	return true;
}

BOOL
FRelationalTreeProvablyErrorFree(CExpression *pexpr, BOOL deterministic, BOOL observableOnly)
{
	if (nullptr == pexpr) return false;
	if (pexpr->Pop()->FScalar())
		return FRowExpressionSafe(pexpr, nullptr, deterministic);
	switch (pexpr->Pop()->Eopid())
	{
		case COperator::EopLogicalMaxOneRow:
			// The operator's own bound is always one, even when it can raise a
			// cardinality violation. Only a guaranteed child bound discharges it.
			return 1 == pexpr->Arity() && (*pexpr)[0]->Pop()->FLogical() &&
				(*pexpr)[0]->DeriveMaxCard().Ull() <= 1 &&
				FRelationalTreeProvablyErrorFree((*pexpr)[0], deterministic);
		case COperator::EopLogicalGbAgg:
		{
			// Audit every grouping key and recurse through all aggregate items
			// and the input. COUNT additionally needs a guaranteed input bound;
			// neither that bound nor MIN/MAX makes its arguments safe.
			const auto *agg = CLogicalGbAgg::PopConvert(pexpr->Pop());
			if (!agg->FGlobal() || 2 != pexpr->Arity() ||
				!(*pexpr)[0]->Pop()->FLogical() ||
				COperator::EopScalarProjectList != (*pexpr)[1]->Pop()->Eopid()) return false;
			if (!FGroupingKeysProvablyErrorFree(agg)) return false;
			// A complete DISTINCT may contain redundant partial stages.
			if (0 == (*pexpr)[1]->Arity())
				return FScalarTreeProvablyErrorFree((*pexpr)[1]) &&
					FRelationalTreeProvablyErrorFree(
						CDSLMatchView::PexprDedupInput(pexpr), deterministic);
			CExpression *input = (*pexpr)[0], *items = (*pexpr)[1];
			if (!FAggregateTreeProvablyErrorFree(items, input) ||
				(deterministic && !FScalarTreeProvablyDeterministic(items))) return false;
			// Grouping keys and COUNT(expr) can observe which rows survived.
			if (deterministic && 0 == agg->Pdrgpcr()->Size() &&
				COperator::EopLogicalLimit == input->Pop()->Eopid())
			{
				for (ULONG i = 0; i < items->Arity(); ++i)
				{
					CExpression *item = (*items)[i];
					if (1 != item->Arity() || COperator::EopScalarAggFunc != (*item)[0]->Pop()->Eopid() ||
						!CScalarAggFunc::PopConvert((*item)[0]->Pop())->FCountStar())
						return FRelationalTreeProvablyErrorFree(input, true);
				}
				return FCardinalityInputProvablySafe(input, true);
			}
			return FRelationalTreeProvablyErrorFree(input, deterministic);
		}
		case COperator::EopLogicalLeftOuterApply:
		{
			// The executor may read a scalar SubPlan here. Its single-row bound
			// and every demanded child must be safe on each outer rebind.
			const auto *apply = CLogicalApply::PopConvert(pexpr->Pop());
			if (3 != pexpr->Arity() || COperator::EopScalarSubquery != apply->EopidOriginSubq() ||
				!CUtils::FScalarConstTrue((*pexpr)[2])) return false;
			CExpression *left = (*pexpr)[0], *right = (*pexpr)[1];
			const auto *selected = apply->PdrgPcrInner();
			if (!left->Pop()->FLogical() || !right->Pop()->FLogical() ||
				!selected || 1 != selected->Size() || 1 != right->DeriveOutputColumns()->Size() ||
				!right->DeriveOutputColumns()->FMember((*selected)[0]) ||
				!left->DeriveOutputColumns()->ContainsAll(right->DeriveOuterReferences())) return false;
			if (1 < right->DeriveMaxCard().Ull())
			{
				auto *ctx = ITask::Self() ? COptCtxt::PoctxtFromTLS() : nullptr;
				if (!ctx || !FAtMostOneDistinctGroup(ctx->Pmp(), right)) return false;
			}
			break;
		}
		case COperator::EopLogicalLimit:
		{
			// A slice can change demand, so certify the whole child even for LIMIT 0.
			CDSLMatchView::SOrderLimit view{};
			const BOOL hasCount = CLogicalLimit::PopConvert(pexpr->Pop())->FHasCount();
			LINT offset = 0, count = 0;
			if (!CDSLMatchView::FOrderLimit(pexpr, &view) ||
				!view.m_pexprChild->Pop()->FLogical() ||
				!FNonnegativeLimitBound(view.m_pexprOffset, deterministic ? &offset : nullptr) ||
				(hasCount && !FNonnegativeLimitBound(view.m_pexprCount, deterministic ? &count : nullptr)) ||
				!FOrderComparisonsProvablyErrorFree(view.m_pos)) return false;
			if (deterministic && (0 != offset || hasCount) && !(hasCount && 0 == count))
			{
				// A partial slice is repeatable when tied rows have identical output values.
				const ULLONG maximum = view.m_pexprChild->DeriveMaxCard().Ull();
				if (GPOPT_MAX_CARD == maximum ||
					(static_cast<ULLONG>(offset) < maximum &&
					 !(0 == offset && hasCount && static_cast<ULLONG>(count) >= maximum)))
				{
					if (view.m_pos->IsEmpty()) return false;
					CAutoRef<CColRefSet> ordered(view.m_pos->PcrsUsed(COptCtxt::PoctxtFromTLS()->Pmp()));
					// A computation on equal sort keys has equal values. The
					// recursive check below still certifies the whole projection.
					CExpression *child = view.m_pexprChild;
					const CColRefSet *computed = nullptr;
					if (COperator::EopLogicalProject == child->Pop()->Eopid() &&
						2 == child->Arity() && CDSLExprListUtils::FComputeList((*child)[1], (*child)[0]) &&
						!(*child)[1]->DeriveHasSubquery() &&
						ordered->ContainsAll((*child)[1]->DeriveUsedColumns()))
						computed = (*child)[1]->DeriveDefinedColumns();
					// Implicit system columns are outside the DSL row. Explicit
					// reads, including system columns, must still be determined.
					CColRefSetIter output(*view.m_pexprChild->DeriveOutputColumns());
					while (output.Advance())
					{
						if (ordered->FMember(output.Pcr()) || (computed && computed->FMember(output.Pcr())) ||
							(observableOnly && !output.Pcr()->FObservable())) continue;
						const CKeyCollection *keys = view.m_pexprChild->DeriveKeyCollection();
						if (nullptr == keys || !keys->FKey(ordered.Value(), false /* exact match */))
							return false;
						break;
					}
				}
			}
			return FRelationalTreeProvablyErrorFree(view.m_pexprChild, deterministic);
		}
		case COperator::EopLogicalSequenceProject:
		{
			if (!FWindowSpecProvablyErrorFree(pexpr)) return false;
			if (FPeerRankingList((*pexpr)[1]))
				return FRankBounded((*pexpr)[0], nullptr) &&
					FRelationalTreeProvablyErrorFree((*pexpr)[0], deterministic);
			// A full-partition MIN/MAX is unaffected by the order of tied rows.
			const auto *window = CLogicalSequenceProject::PopConvert(pexpr->Pop());
			if (window->FHasOrderSpecs())
			{
				if (1 != window->Pdrgpos()->Size() || 1 != window->Pdrgpwf()->Size() ||
					CWindowFrame::IsEmpty((*window->Pdrgpwf())[0])) return false;
				const COrderSpec *order = (*window->Pdrgpos())[0];
				for (ULONG i = 0; i < order->UlSortColumns(); ++i)
				{
					const IMDType *type = order->Pcr(i)->RetrieveType();
					if ((IMDType::EtiInt4 != type->GetDatumType() &&
						 IMDType::EtiInt8 != type->GetDatumType() &&
						 IMDType::EtiBool != type->GetDatumType()) ||
						COrderSpec::EntAuto <= order->Ent(i)) return false;
				}
			}
			for (ULONG i = 0; i < window->Pdrgpwf()->Size(); ++i)
			{
				const CWindowFrame *frame = (*window->Pdrgpwf())[i];
				// RANGE CURRENT ROW includes all peers when ORDER BY is empty.
				if (CWindowFrame::EfbUnboundedPreceding != frame->EfbLeading() ||
					(CWindowFrame::EfbUnboundedFollowing != frame->EfbTrailing() &&
					 !(!window->FHasOrderSpecs() && CWindowFrame::EfsRange == frame->Efs() &&
					   CWindowFrame::EfbCurrentRow == frame->EfbTrailing())) ||
					frame->PexprLeading() || frame->PexprTrailing() ||
					(CWindowFrame::EfesNone != frame->Efes() &&
					 CWindowFrame::EfesNulls != frame->Efes())) return false;
			}
			break;
		}
		case COperator::EopLogicalUnion:
		case COperator::EopLogicalIntersect:
		case COperator::EopLogicalDifference:
		case COperator::EopLogicalIntersectAll:
		case COperator::EopLogicalDifferenceAll:
		{
			// Total comparisons do not prove that repeated executions choose
			// the same representative from each SQL equality class.
			if (deterministic) return false;
			const auto id = pexpr->Pop()->Eopid();
			const BOOL ranked = id == COperator::EopLogicalIntersectAll ||
				id == COperator::EopLogicalDifferenceAll;
			const auto *set = CLogicalSetOp::PopConvert(pexpr->Pop());
			const auto *keys = set->PdrgpcrOutput();
			const auto *arms = set->PdrgpdrgpcrInput();
			if (pexpr->Arity() < 2 || arms->Size() != pexpr->Arity()) return false;
			for (ULONG i = 0; i < keys->Size(); ++i)
				if (!FStoredGroupingComparisonProvablyErrorFree((*keys)[i]->RetrieveType())) return false;
			for (ULONG i = 0; i < arms->Size(); ++i)
			{
				const auto *cols = (*arms)[i];
				if (cols->Size() != keys->Size() || !(*pexpr)[i]->Pop()->FLogical()) return false;
				for (ULONG j = 0; j < keys->Size(); ++j)
					if (!(*cols)[j]->RetrieveType()->MDId()->Equals((*keys)[j]->RetrieveType()->MDId()))
						return false;
				// ALL variants pair duplicates using ROW_NUMBER on each input.
				if (ranked && !FRankBounded((*pexpr)[i], cols)) return false;
			}
			break;
		}
		case COperator::EopLogicalGet:
		case COperator::EopLogicalConstTableGet:
			return 0 == pexpr->Arity();
		case COperator::EopLogicalSelect:
		case COperator::EopLogicalProject:
			return 2 == pexpr->Arity() && (*pexpr)[0]->Pop()->FLogical() &&
				FRowExpressionSafe((*pexpr)[1], (*pexpr)[0], deterministic) &&
				FRelationalTreeProvablyErrorFree((*pexpr)[0], deterministic);
		case COperator::EopLogicalInnerJoin:
		case COperator::EopLogicalLeftOuterJoin:
		case COperator::EopLogicalFullOuterJoin:
		case COperator::EopLogicalLeftSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoinNotIn:
		case COperator::EopLogicalUnionAll:
			break;
		default:
			// Cardinality assertions, dynamic LIMITs, window frames,
			// and opaque/CTE inputs need their own totality contracts. A table
			// placeholder is not evidence that an arbitrary subtree cannot err.
			return false;
	}
	// A truncated memo binding cannot certify the missing children.
	if (0 == pexpr->Arity()) return false;
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		if (!FRelationalTreeProvablyErrorFree((*pexpr)[ul], deterministic)) return false;
	}
	return true;
}

BOOL
FDeferredColumnsProvablySafe(CExpression *source, const CColRefSet *used,
	BOOL deterministic, BOOL allowQuantified)
{
	if (nullptr == source || 0 == used->Size()) return true;
	// A truncated Memo binding can hide the correlated producer of a used column.
	if (source->Pgexpr() && source->Arity() != source->Pgexpr()->Arity()) return false;
	const auto id = source->Pop()->Eopid();
	if (id == COperator::EopLogicalInnerCorrelatedApply ||
		id == COperator::EopLogicalLeftOuterCorrelatedApply)
	{
		const auto *apply = CLogicalApply::PopConvert(source->Pop());
		CColRefArray *selected = apply->PdrgPcrInner();
		for (ULONG i = 0; nullptr != selected && i < selected->Size(); ++i)
		{
			if (!used->FMember((*selected)[i])) continue;
			// ANY/ALL consume a stream, not a scalar row. Eager evaluation
			// requires both the stream and every comparison to be safe.
			const auto origin = apply->EopidOriginSubq();
			if (allowQuantified && 3 == source->Arity() &&
				(origin == COperator::EopScalarSubqueryAny || origin == COperator::EopScalarSubqueryAll) &&
				FQueryDemandInsensitive((*source)[2]) &&
				FRelationalTreeProvablyErrorFree((*source)[1], true))
				break;
			if (3 != source->Arity() ||
				COperator::EopScalarSubquery != apply->EopidOriginSubq() ||
				!CDSLMatchView::FSelectedSubqueryInput((*source)[1], (*selected)[i]) ||
				1 < (*source)[1]->DeriveMaxCard().Ull() ||
				!FRelationalTreeProvablyErrorFree((*source)[1], deterministic))
				return false;
		}
	}
	for (ULONG i = 0; i < source->Arity(); ++i)
		if (!FDeferredColumnsProvablySafe((*source)[i], used, deterministic, allowQuantified)) return false;
	return true;
}

BOOL
FScalarTreeProvablyDeterministic(CExpression *pexpr)
{
	if (!pexpr->Pop()->FScalar()) return false;
	if (COperator::EopScalarSubquery == pexpr->Pop()->Eopid())
		return FScalarTreeProvablyErrorFree(pexpr) &&
			FRelationalTreeProvablyErrorFree((*pexpr)[0], true);
	if (COperator::EopScalarSubqueryAny == pexpr->Pop()->Eopid() ||
		COperator::EopScalarSubqueryAll == pexpr->Pop()->Eopid())
	{
		return FScalarTreeProvablyErrorFree(pexpr) &&
			FRelationalTreeProvablyErrorFree((*pexpr)[0], true) &&
			FScalarTreeProvablyDeterministic((*pexpr)[1]);
	}
	if (COperator::EopScalarSubqueryExists == pexpr->Pop()->Eopid() ||
		COperator::EopScalarSubqueryNotExists == pexpr->Pop()->Eopid())
	{
		// Repeatability follows from the audited existential observation,
		// not from immutable function metadata alone.
		return 1 == pexpr->Arity() && (*pexpr)[0]->Pop()->FLogical() &&
			FExistenceInputProvablySafe((*pexpr)[0], true);
	}
	if (pexpr->DeriveHasSubquery())
		for (ULONG i = 0; i < pexpr->Arity(); i++)
			if (!FScalarTreeProvablyDeterministic((*pexpr)[i])) return false;
	return !pexpr->DeriveHasNonScalarFunction() &&
		IMDFunction::EfsImmutable ==
			pexpr->DeriveScalarFunctionProperties()->Efs();
}

BOOL
FQueryDemandInsensitive(CExpression *pexpr)
{
	// A filter or row projection preserves the visible row contract of
	// its input only if its expressions cannot observe hidden tie breakers.
	while (pexpr && 2 == pexpr->Arity() && (*pexpr)[0]->Pop()->FLogical() &&
		   (COperator::EopLogicalProject == pexpr->Pop()->Eopid() ||
			COperator::EopLogicalSelect == pexpr->Pop()->Eopid()))
	{
		CExpression *scalar = (*pexpr)[1];
		if (!CDSLExprListUtils::FRowScalar(scalar) || scalar->DeriveHasSubquery()) break;
		CColRefSetIter used(*scalar->DeriveUsedColumns());
		while (used.Advance())
			if (!used.Pcr()->FObservable())
				return FRelationalTreeProvablyErrorFree(pexpr, true);
		if (!FRowExpressionSafe(scalar, (*pexpr)[0], true)) return false;
		pexpr = (*pexpr)[0];
	}
	return FRelationalTreeProvablyErrorFree(pexpr, true, true /* observableOnly */);
}

BOOL
FProjectSetCollapseSafe(CExpression *upper, CExpression *lower)
{
	if (!upper->DeriveHasNonScalarFunction()) return true;
	// ProjectSet evaluates scalar siblings on each round, including its final empty round.
	if (upper->Pgexpr() && upper->Arity() != upper->Pgexpr()->Arity()) return false;
	for (ULONG i = 0; i < upper->Arity(); ++i)
	{
		CExpression *item = (*upper)[i];
		if (!item->DeriveHasNonScalarFunction() && !FQueryDemandInsensitive(item))
			return false;
	}
	// Merging an upper SRF into a scalar project also changes demand on its items.
	return lower->DeriveHasNonScalarFunction() || FQueryDemandInsensitive(lower);
}

static BOOL
FBoundInputDemandInsensitive(CMemoryPool *mp, CExpression *input, const CColRefArray *globalKeys = nullptr)
{
	if (globalKeys) input = CDSLMatchView::PexprDedupInput(input, globalKeys);
	if (FQueryDemandInsensitive(input)) return true;
	if (nullptr == input->Pgexpr() || 0 != input->Arity()) return false;
	CBinding binding;
	CAutoRef<CExpression> tree(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternTree(mp)));
	CAutoRef<CExpression> expanded(binding.PexprExtract(mp, input->Pgexpr(), tree.Value(), nullptr));
	return expanded.Value() && FQueryDemandInsensitive(globalKeys
		? CDSLMatchView::PexprDedupInput(expanded.Value(), globalKeys) : expanded.Value());
}

CColRefArray *
PdrgpcrMinimalGrouping(CMemoryPool *mp, CExpression *group, const CColRefArray *keys)
{
	if (nullptr == keys || 0 == keys->Size() || nullptr == group ||
		COperator::EopLogicalGbAgg != group->Pop()->Eopid() || 2 != group->Arity())
		return nullptr;
	auto *agg = CLogicalGbAgg::PopConvert(group->Pop());
	if (!agg->FGlobal() || nullptr != agg->PdrgpcrMinimal() ||
		!CColRef::Equals(agg->Pdrgpcr(), keys) || !FGroupingKeysSafeForRewrite(mp, group))
		return nullptr;

	CAutoRef<CColRefSet> grouping(GPOS_NEW(mp) CColRefSet(mp, keys));
	if (0 == (*group)[1]->Arity())
	{
		// DISTINCT on an input key can already be removed altogether.
		const auto *input_keys = (*group)[0]->DeriveKeyCollection();
		if (nullptr != input_keys && input_keys->FKey(grouping.Value(), false))
			return nullptr;
	}
	CAutoRef<CColRefSet> covered(GPOS_NEW(mp) CColRefSet(mp));
	CAutoRef<CColRefSet> minimal(GPOS_NEW(mp) CColRefSet(mp));
	const auto *fds = group->DeriveFunctionalDependencies();
	for (ULONG i = 0; nullptr != fds && i < fds->Size(); ++i)
	{
		const auto *fd = (*fds)[i];
		if (fd->FIncluded(grouping.Value()))
		{
			covered->Include(fd->PcrsKey());
			covered->Include(fd->PcrsDetermined());
			minimal->Include(fd->PcrsKey());
		}
	}
	return covered->Equals(grouping.Value()) && 0 < minimal->Size()
		? minimal->Pdrgpcr(mp) : nullptr;
}

BOOL
FCanDiscardGroupingKeys(CMemoryPool *mp, CExpression *group,
						const CColRefArray *retained, CExpression *project)
{
	const auto *agg = CLogicalGbAgg::PopConvert(group->Pop());
	if (!FGroupingKeysProvablyErrorFree(agg)) return false;
	// A discarded grouping key can be the only consumer of a throwing or
	// volatile computation. Do not let column pruning erase its evaluation.
	for (ULONG i = 0; i < agg->Pdrgpcr()->Size(); ++i)
		if (gpos::ulong_max == retained->IndexOf((*agg->Pdrgpcr())[i]))
			return project ? FBoundInputDemandInsensitive(mp, (*project)[0])
				: FBoundInputDemandInsensitive(mp, (*group)[0], agg->Pdrgpcr());
	return true;
}

// Native set-operation patterns bind Memo leaves. Inspect their logical inputs
// before introducing an existence test that may stop consuming either arm.
BOOL
FSetInputsDemandInsensitive(CMemoryPool *mp, CExpression *setop)
{
	for (ULONG i = 0; i < setop->Arity(); ++i)
		if (!FBoundInputDemandInsensitive(mp, (*setop)[i])) return false;
	return true;
}

// Narrowing DISTINCT can remove both a key's comparison and the expression
// that produced it. The relational proof assumes both evaluations are total.
BOOL
FCanNarrowDistinctUnion(CMemoryPool *mp, CExpression *setop, const CColRefArray *output)
{
	if (COperator::EopLogicalUnion != setop->Pop()->Eopid()) return true;
	const auto *keys = CLogicalSetOp::PopConvert(setop->Pop())->PdrgpcrOutput();
	if (CColRef::Equals(keys, output)) return true;
	CAutoRef<CColRefSet> source(GPOS_NEW(mp) CColRefSet(mp, keys));
	CAutoRef<CColRefSet> retained(GPOS_NEW(mp) CColRefSet(mp, output));
	if (!source->ContainsAll(retained.Value()) || source->Equals(retained.Value())) return true;

	for (ULONG i = 0; i < keys->Size(); ++i)
	{
		const IMDType *type = (*keys)[i]->RetrieveType();
		if (!FStoredGroupingComparisonProvablyErrorFree(type) && !GroupingComparisonDomain(type))
			return false;
	}
	return FSetInputsDemandInsensitive(mp, setop);
}

BOOL
FExpressionProvesNotNull(CMemoryPool *mp, CExpression *pexpr,
						 const CColRef *pcr)
{
	if (nullptr == pexpr ||
		!pexpr->DeriveOutputColumns()->FMember(pcr))
	{
		return false;
	}
	if (pexpr->DeriveNotNullColumns()->FMember(pcr) ||
		FSelectionChainRejectsNull(mp, pexpr, pcr))
	{
		return true;
	}

	// ORCA's root not-null property is deliberately conservative for several
	// join shapes. Follow only children whose rows cannot be null-extended by
	// the current operator; the opposite side of an outer join remains rejected.
	switch (pexpr->Pop()->Eopid())
	{
		case COperator::EopLogicalSelect:
		case COperator::EopLogicalProject:
		case COperator::EopLogicalSequenceProject:
		case COperator::EopLogicalLimit:
			return 0 < pexpr->Arity() &&
				   FExpressionProvesNotNull(mp, (*pexpr)[0], pcr);

		case COperator::EopLogicalInnerJoin:
		case COperator::EopLogicalInnerApply:
			for (ULONG ul = 0; ul < 2 && ul < pexpr->Arity(); ul++)
			{
				if (FExpressionProvesNotNull(mp, (*pexpr)[ul], pcr))
				{
					return true;
				}
			}
			return false;

		case COperator::EopLogicalLeftOuterJoin:
		case COperator::EopLogicalLeftOuterApply:
		case COperator::EopLogicalLeftSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoinNotIn:
			return 0 < pexpr->Arity() &&
				   FExpressionProvesNotNull(mp, (*pexpr)[0], pcr);

		case COperator::EopLogicalRightOuterJoin:
			return 1 < pexpr->Arity() &&
				   FExpressionProvesNotNull(mp, (*pexpr)[1], pcr);

		default:
			return false;
	}
}

}  // namespace dslproperties
}  // namespace gpopt
