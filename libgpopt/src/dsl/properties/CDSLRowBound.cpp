// Row-count evidence shared by aggregate and window safety checks.
#include "gpopt/dsl/CDSLExpressionProperties.h"

#include "gpos/common/CBitSetIter.h"
#include "gpopt/base/CColRefTable.h"
#include "gpopt/operators/CExpression.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGet.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarIdent.h"
#include "naucrates/md/CMDIdGPDB.h"
#include "naucrates/md/CMDTypeInt4GPDB.h"

using namespace gpopt;

namespace gpopt::dslproperties
{
// Filters and scalar projections preserve a scan's row bound even when they drop its key.
static CExpression *
PexprRowBoundSource(CExpression *input)
{
	while (input && (input->Pop()->Eopid() == COperator::EopLogicalSelect ||
					 input->Pop()->Eopid() == COperator::EopLogicalProject))
	{
		if (input->Arity() != 2 || (*input)[1]->DeriveHasNonScalarFunction()) return nullptr;
		input = (*input)[0];
	}
	return input;
}

static BOOL
FLocalHeap(CExpression *input)
{
	if (!input || input->Pop()->Eopid() != COperator::EopLogicalGet) return false;
	const auto *table = CLogicalGet::PopConvert(input->Pop())->Ptabdesc();
	return !table->IsPartitioned() &&
		table->GetRelDistribution() == IMDRelation::EreldistrMasterOnly &&
		table->RetrieveRelStorageType() == IMDRelation::ErelstorageHeap;
}

static BOOL
FInt4ScanKey(CExpression *input, const CColRef *lookup = nullptr)
{
	if (!FLocalHeap(input)) return false;
	if (lookup && (lookup->Ecrt() != CColRef::EcrtTable ||
				   !input->DeriveOutputColumns()->FMember(lookup)))
		return false;
	const auto *table = CLogicalGet::PopConvert(input->Pop())->Ptabdesc();
	const auto *keys = table->PdrgpbsKeys();
	for (ULONG i = 0; i < keys->Size(); ++i)
	{
		const auto *key = (*keys)[i];
		if (key->Size() != 1) continue;
		CBitSetIter pos(*key);
		if (!pos.Advance()) continue;
		const auto *column = table->Pcoldesc(pos.Bit());
		if (lookup && static_cast<const CColRefTable *>(lookup)->AttrNum() != column->AttrNum()) continue;
		if (!column->IsNullable() && column->RetrieveType()->MDId()->Equals(&CMDIdGPDB::m_mdid_int4))
			return true;
	}
	return false;
}

// A mandatory int4 equality against a single-column key allows at most
// one match per incoming row. Extra conjuncts can only remove matches.
static BOOL
FInt4KeyLookup(CExpression *predicate, CExpression *scan, const CColRefSet *other)
{
	if (CPredicateUtils::FAnd(predicate))
	{
		for (ULONG i = 0; i < predicate->Arity(); ++i)
			if (FInt4KeyLookup((*predicate)[i], scan, other)) return true;
		return false;
	}
	if (predicate->Pop()->Eopid() != COperator::EopScalarCmp || predicate->Arity() != 2 ||
		!FOperatorOid(CScalarCmp::PopConvert(predicate->Pop())->MdIdOp(), GPDB_INT4_EQ_OP) ||
		(*predicate)[0]->Pop()->Eopid() != COperator::EopScalarIdent ||
		(*predicate)[1]->Pop()->Eopid() != COperator::EopScalarIdent)
		return false;
	auto *left = CScalarIdent::PopConvert((*predicate)[0]->Pop())->Pcr();
	auto *right = CScalarIdent::PopConvert((*predicate)[1]->Pop())->Pcr();
	return (other->FMember(left) && FInt4ScanKey(scan, right)) ||
		(other->FMember(right) && FInt4ScanKey(scan, left));
}

static BOOL
FInt4KeyBoundsRows(CExpression *input)
{
	if (!input || input->Pop()->Eopid() != COperator::EopLogicalInnerJoin || input->Arity() != 3)
		return FInt4ScanKey(input);
	for (ULONG i = 0; i < 2; ++i)
	{
		auto *anchor = (*input)[i];
		auto *scan = PexprRowBoundSource((*input)[1 - i]);
		if (!scan || scan->Pop()->Eopid() != COperator::EopLogicalGet) continue;
		auto *columns = anchor->DeriveOutputColumns();
		if (!columns->FIntersects(scan->DeriveOutputColumns()) &&
			FInt4KeyLookup((*input)[2], scan, columns) && FInt4KeyBoundsRows(PexprRowBoundSource(anchor)))
			return true;
	}
	return false;
}

// A successful evaluation yields at most this many rows. Never use estimates.
ULLONG
UllRowBound(CExpression *input)
{
	if (!input) return ullong_max;
	switch (input->Pop()->Eopid())
	{
		case COperator::EopLogicalConstTableGet:
			return CLogicalConstTableGet::PopConvert(input->Pop())->Pdrgpdrgpdatum()->Size();
		case COperator::EopLogicalMaxOneRow:
			return 1;
		case COperator::EopLogicalUnion:
		case COperator::EopLogicalUnionAll:
		{
			if (input->Arity() < 2) return ullong_max;
			ULLONG total = 0;
			for (ULONG i = 0; i < input->Arity(); ++i)
			{
				const ULLONG rows = UllRowBound((*input)[i]);
				if (rows > lint_max - total) return ullong_max;
				total += rows;
			}
			return total;
		}
		case COperator::EopLogicalIntersect:
		case COperator::EopLogicalIntersectAll:
			return input->Arity() == 2
				? std::min(UllRowBound((*input)[0]), UllRowBound((*input)[1])) : ullong_max;
		case COperator::EopLogicalDifference:
		case COperator::EopLogicalDifferenceAll:
			return input->Arity() == 2 ? UllRowBound((*input)[0]) : ullong_max;
		case COperator::EopLogicalGbAgg:
		{
			const auto *agg = CLogicalGbAgg::PopConvert(input->Pop());
			// Empty keys produce at most one row. Each nonempty key group
			// consumes at least one input row and produces at most one row.
			if (!agg->FGlobal() || agg->FGeneratesDuplicates() || input->Arity() != 2 ||
				(*input)[1]->DeriveHasNonScalarFunction()) return ullong_max;
			return agg->Pdrgpcr()->Size() == 0 ? 1 : UllRowBound((*input)[0]);
		}
		case COperator::EopLogicalGet:
			// Visible rows in one local heap have distinct 32+16 bit item pointers.
			return FLocalHeap(input) ? (1ULL << 48) : ullong_max;
		case COperator::EopLogicalLeftSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoinNotIn:
			// Multiple right matches cannot duplicate a left occurrence.
			return input->Arity() == 3 && FQueryDemandInsensitive(input)
				? UllRowBound((*input)[0]) : ullong_max;
		case COperator::EopLogicalInnerJoin:
		case COperator::EopLogicalLeftOuterJoin:
		{
			if (input->Arity() != 3) return ullong_max;
			ULLONG bound = 1ULL << 32;
			const BOOL outer = input->Pop()->Eopid() == COperator::EopLogicalLeftOuterJoin;
			if (outer || !FInt4KeyBoundsRows(input))
			{
				// A lateral input is evaluated separately for each outer row.
				if (!(*input)[1]->DeriveOuterReferences()->IsDisjoint((*input)[0]->DeriveOutputColumns()))
					return ullong_max;
				// An unmatched left row survives even when the right input is empty.
				const ULLONG left = UllRowBound((*input)[0]);
				ULLONG right = UllRowBound((*input)[1]);
				if (outer && !right) right = 1;
				if (left > lint_max || right > lint_max || (right && left > lint_max / right))
					return ullong_max;
				bound = left * right;
			}
			return FQueryDemandInsensitive(input) ? bound : ullong_max;
		}
		case COperator::EopLogicalLimit:
		{
			const auto *limit = CLogicalLimit::PopConvert(input->Pop());
			if (3 != input->Arity()) return ullong_max;
			LINT bound;
			if (limit->FGlobal() && limit->FHasCount() &&
				FNonnegativeLimitBound((*input)[2], &bound))
				return static_cast<ULLONG>(bound);
			return UllRowBound((*input)[0]);
		}
		case COperator::EopLogicalSelect:
		case COperator::EopLogicalProject:
		case COperator::EopLogicalSequenceProject:
			return 2 == input->Arity() && !(*input)[1]->DeriveHasNonScalarFunction()
				? UllRowBound((*input)[0]) : ullong_max;
		default:
			return ullong_max;
	}
}

}  // namespace gpopt::dslproperties
