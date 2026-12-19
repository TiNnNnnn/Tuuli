//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLEnums.cpp
//
//	@doc:
//		Static lookup tables for the DSL operator/constraint enums. Every
//		The shared prefix is transcribed from WeTune's Java source. Compute, Expr,
//		and ExprListEq extend the shared DSL for explicit ComputeScalar/LET
//		semantics and are appended so existing enum identities remain stable.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLEnums.h"

#include "../legacy/CDSLLegacySyntax.h"

#include "gpos/common/clibwrapper.h"

using namespace gpopt;

BOOL
CDSLConstraintKindTable::FBindingMetadata(EDslConstraintKind kind)
{
	return FColumnDerivation(kind) || FScalarLiteral(kind) ||
		EdslconOrderEmpty == kind || EdslconRankAttrs == kind ||
		EdslconPredicateDomainSplit == kind ||
		EdslconPredicateAnd == kind || EdslconSliceCompose == kind;
}

BOOL
CDSLConstraintKindTable::FScalarLiteral(EDslConstraintKind kind)
{
	return EdslconScalarOne == kind || EdslconScalarZero == kind;
}

BOOL
CDSLConstraintKindTable::FUnionSignature(EDslConstraintKind kind, EDslSymbolKind result,
										EDslSymbolKind left, EDslSymbolKind right)
{
	if (result != left) return false;
	if (EdslconAttrsUnion == kind)
		return EdslsymAttrs == result && EdslsymAttrs == right;
	return EdslconSchemaUnion == kind && EdslsymSchema == result &&
		(EdslsymAttrs == right || EdslsymSchema == right);
}

BOOL
CDSLConstraintKindTable::FColumnDerivation(EDslConstraintKind kind)
{
	return EdslconAttrsEmpty == kind || EdslconAttrsUnion == kind ||
		EdslconSchemaUnion == kind || EdslconAttrsIntersect == kind ||
		EdslconOutputAttrs == kind || EdslconKeyAttrs == kind || EdslconSchemaFromAttrs == kind ||
		EdslconFuncAttrs == kind;
}

namespace
{
enum class Side { Both, Source, Target };

// Keep the spelling, signature, use in a rule and ORCA dispatch together.
// Input and Bind have no direct ORCA root. Proj* groups on the projected
// columns. A star on a set operation selects its DISTINCT operator.
struct SDslOpDesc
{
	EDslOpKind edslop;
	const CHAR *sz_name;
	ULONG ul_children;
	ULONG ul_syms;
	Side side;
	COperator::EOperatorId op;
	EDslSymbolKind rgesymk[GPOPT_DSL_MAX_OP_SYMS];
	COperator::EOperatorId distinct_op = op;
};

constexpr SDslOpDesc rg_op_desc[] = {
	{EdslopInput, "Input", 0, 1, Side::Both, COperator::EopSentinel,
	 {EdslsymTable}},
	{EdslopInnerJoin, "InnerJoin", 2, 7, Side::Both, COperator::EopLogicalInnerJoin,
	 {EdslsymAttrs, EdslsymAttrs, EdslsymAttrs, EdslsymSchema,
	  EdslsymPred, EdslsymAttrs, EdslsymAttrs}},
	{EdslopLeftJoin, "LeftJoin", 2, 7, Side::Both, COperator::EopLogicalLeftOuterJoin,
	 {EdslsymAttrs, EdslsymAttrs, EdslsymAttrs, EdslsymSchema,
	  EdslsymPred, EdslsymAttrs, EdslsymAttrs}},
	{EdslopFilter, "Filter", 1, 3, Side::Both, COperator::EopLogicalSelect,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs}},
	{EdslopInSubFilter, "InSubFilter", 2, 5, Side::Both, COperator::EopLogicalLeftSemiApplyIn,
	 {EdslsymAttrs, EdslsymAttrs, EdslsymPred, EdslsymAttrs,
	  EdslsymAttrs}},
	{EdslopExists, "Exists", 2, 0, Side::Both, COperator::EopLogicalLeftSemiApply,
	 {}},
	{EdslopNotExists, "NotExists", 2, 0, Side::Both, COperator::EopLogicalLeftAntiSemiApply,
	 {}},
	{EdslopProj, "Proj", 1, 2, Side::Both, COperator::EopLogicalProject,
	 {EdslsymAttrs, EdslsymSchema}, COperator::EopLogicalGbAgg},
	{EdslopAgg, "Agg", 1, 6, Side::Both, COperator::EopLogicalGbAgg,
	 {EdslsymAttrs, EdslsymAttrs, EdslsymAttrs, EdslsymFunc, EdslsymSchema,
	  EdslsymPred}},
	// ORCA fuses Limit(Sort(child)) into a single CLogicalLimit.
	{EdslopSort, "Sort", 1, 1, Side::Both, COperator::EopLogicalLimit,
	 {EdslsymAttrs}},
	{EdslopLimit, "Limit", 1, 2, Side::Both, COperator::EopLogicalLimit,
	 {EdslsymScalar, EdslsymScalar}},
	{EdslopUnion, "Union", 2, 4, Side::Both, COperator::EopLogicalUnionAll,
	 {EdslsymAttrs, EdslsymSchema, EdslsymAttrs, EdslsymAttrs}, COperator::EopLogicalUnion},
	{EdslopCompute, "Compute", 1, 3, Side::Both, COperator::EopLogicalProject,
	 {EdslsymExpr, EdslsymAttrs, EdslsymSchema}},
	{EdslopAny, "Any", 2, 2, Side::Both, COperator::EopLogicalLeftSemiApplyIn,
	 {EdslsymPred, EdslsymAttrs}},
	{EdslopAll, "All", 2, 2, Side::Both, COperator::EopLogicalLeftAntiSemiApplyNotIn,
	 {EdslsymPred, EdslsymAttrs}},
	{EdslopEmpty, "Empty", 0, 1, Side::Both, COperator::EopLogicalConstTableGet,
	 {EdslsymTable}},
	{EdslopSemiJoin, "SemiJoin", 2, 3, Side::Both, COperator::EopLogicalLeftSemiJoin,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs}},
	{EdslopSemiApply, "SemiApply", 2, 4, Side::Both, COperator::EopLogicalLeftSemiApply,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs, EdslsymAttrs}},
	{EdslopAntiJoin, "AntiJoin", 2, 3, Side::Both, COperator::EopLogicalLeftAntiSemiJoin,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs}},
	{EdslopAntiApply, "AntiApply", 2, 4, Side::Both, COperator::EopLogicalLeftAntiSemiApply,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs, EdslsymAttrs}},
	{EdslopInnerApply, "InnerApply", 2, 4, Side::Both, COperator::EopLogicalInnerApply,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs, EdslsymAttrs}},
	{EdslopLeftOuterApply, "LeftApply", 2, 4, Side::Both, COperator::EopLogicalLeftOuterApply,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs, EdslsymAttrs}},
	{EdslopAntiJoinNotIn, "AntiJoinNotIn", 2, 6, Side::Both, COperator::EopLogicalLeftAntiSemiJoinNotIn,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs, EdslsymPred,
	  EdslsymAttrs, EdslsymAttrs}},
	{EdslopAntiApplyNotIn, "AntiApplyNotIn", 2, 4, Side::Both, COperator::EopLogicalLeftAntiSemiApplyNotIn,
	 {EdslsymPred, EdslsymAttrs, EdslsymAttrs, EdslsymAttrs}},
	{EdslopWindowRows, "WindowRows", 1, 3, Side::Both, COperator::EopLogicalSequenceProject,
	 {EdslsymAttrs, EdslsymOrder, EdslsymWindow}},
	{EdslopWindowFrame, "Window", 1, 4, Side::Both, COperator::EopLogicalSequenceProject,
	 {EdslsymAttrs, EdslsymOrder, EdslsymFrame, EdslsymWindow}},
	{EdslopMaxOneRow, "MaxOneRow", 1, 0, Side::Source, COperator::EopLogicalMaxOneRow,
	 {}},
	// The target builds SequenceProject followed by Assert.
	{EdslopAssertMaxOneRow, "AssertMaxOneRow", 1, 0, Side::Target, COperator::EopLogicalAssert,
	 {}},
	{EdslopIntersect, "Intersect", 2, 4, Side::Both, COperator::EopLogicalIntersectAll,
	 {EdslsymAttrs, EdslsymSchema, EdslsymAttrs, EdslsymAttrs},
	 COperator::EopLogicalIntersect},
	{EdslopExcept, "Except", 2, 4, Side::Both, COperator::EopLogicalDifferenceAll,
	 {EdslsymAttrs, EdslsymSchema, EdslsymAttrs, EdslsymAttrs},
	 COperator::EopLogicalDifference},
	{EdslopRowNumber, "RowNumber", 1, 3, Side::Both, COperator::EopLogicalSequenceProject,
	 {EdslsymAttrs, EdslsymOrder, EdslsymRank}},
	{EdslopFullJoin, "FullJoin", 2, 7, Side::Both, COperator::EopLogicalFullOuterJoin,
	 {EdslsymAttrs, EdslsymAttrs, EdslsymAttrs, EdslsymSchema,
	  EdslsymPred, EdslsymAttrs, EdslsymAttrs}},
	{EdslopCTEConsumer, "CTEConsumer", 0, 1, Side::Source, COperator::EopLogicalCTEConsumer,
	 {EdslsymTable}},
	{EdslopCTEAnchor, "CTEAnchor", 1, 0, Side::Source, COperator::EopLogicalCTEAnchor,
	 {}},
	{EdslopBind, "Bind", 1, 2, Side::Target, COperator::EopSentinel,
	 {EdslsymScalar, EdslsymAttrs}},
	{EdslopProjectSet, "ProjectSet", 1, 3, Side::Both, COperator::EopLogicalProject,
	 {EdslsymExpr, EdslsymAttrs, EdslsymSchema}},
};

constexpr ULONG ul_num_ops = GPOS_ARRAY_SIZE(rg_op_desc);
static_assert(ul_num_ops == EdslopSentinel);
static_assert([] {
	for (ULONG i = 0; i < ul_num_ops; ++i)
	{
		if (rg_op_desc[i].edslop != i) return false;
	}
	return true;
}(), "DSL operator table must follow EDslOpKind");

const SDslOpDesc *
PdescOp(EDslOpKind edslop)
{
	GPOS_ASSERT(static_cast<ULONG>(edslop) < ul_num_ops);
	return &rg_op_desc[edslop];
}

// Constraint descriptor. Order MUST match EDslConstraintKind.
struct SDslConDesc
{
	EDslConstraintKind edslcon;
	const CHAR *sz_name;
	ULONG ul_arity;
	EDslSymbolKind equality_type = EdslsymSentinel;
};

// Source: Constraint.java Kind(numSyms).
const SDslConDesc rg_con_desc[] = {
	{EdslconTableEq, "TableEq", 2, EdslsymTable},
	{EdslconAttrsEq, "AttrsEq", 2, EdslsymAttrs},
	{EdslconPredicateEq, "PredicateEq", 2, EdslsymPred},
	{EdslconSchemaEq, "SchemaEq", 2, EdslsymSchema},
	{EdslconFuncEq, "FuncEq", 2, EdslsymFunc},
	{EdslconScalarEq, "ScalarEq", 2, EdslsymScalar},
	{EdslconAttrsSub, "AttrsSub", 2},	{EdslconUnique, "Unique", 2},
	{EdslconNotNull, "NotNull", 2},		{EdslconReference, "Reference", 4},
	{EdslconErrorFree, "ErrorFree", 1},
	{EdslconDeterministic, "Deterministic", 1},
	{EdslconExprListEq, "ExprListEq", 2, EdslsymExpr},
	{EdslconExprConcat, "ExprConcat", 3},
	{EdslconDepsDisjoint, "DepsDisjoint", 2},
	{EdslconExprSplit, "ExprSplit", 4},
	{EdslconAttrsIntersect, "AttrsIntersect", 3},
	{EdslconPredicateFalse, "PredicateFalse", 1},
	{EdslconScalarOne, "ScalarOne", 1},
	{EdslconScalarZero, "ScalarZero", 1},
	{EdslconAttrsEmpty, "AttrsEmpty", 1},
	{EdslconAttrsNonEmpty, "AttrsNonEmpty", 1},
	{EdslconPredicateAnd, "PredicateAnd", 3},
	{EdslconAttrsUnion, "AttrsUnion", 3},
	{EdslconSchemaUnion, "SchemaUnion", 3},
	{EdslconMinimalGrouping, "MinimalGrouping", 2},
	{EdslconCorrelationEquality, "CorrelationEquality", 3},
	{EdslconOrderEq, "OrderEq", 2, EdslsymOrder},
	{EdslconWindowEq, "WindowEq", 2, EdslsymWindow},
	{EdslconFrameEq, "FrameEq", 2, EdslsymFrame},
	{EdslconCumulativeFrame, "CumulativeFrame", 1},
	{EdslconFullPartitionFrame, "FullPartitionFrame", 1},
	{EdslconBoundedRowsFrame, "BoundedRowsFrame", 3},
	{EdslconRowsFrame, "RowsFrame", 3},
	{EdslconOutputAttrs, "OutputAttrs", 2},
	{EdslconSchemaFromAttrs, "SchemaFromAttrs", 2},
	{EdslconPredicateDomainSplit, "PredicateDomainSplit", 9},
	{EdslconFuncAttrs, "FuncAttrs", 2},
	{EdslconNullOnEmpty, "NullOnEmpty", 1},
	{EdslconEmptyInputCompensation, "EmptyInputCompensation", 4},
	{EdslconPredicateNullSafeEq, "PredicateNullSafeEq", 3},
	{EdslconRankEq, "RankEq", 2, EdslsymRank},
	{EdslconOrderEmpty, "OrderEmpty", 1},
	{EdslconRankAttrs, "RankAttrs", 2},
	{EdslconExprNulls, "ExprNulls", 3},
	{EdslconTableShared, "TableShared", 2},
	{EdslconPredicateNotTrue, "PredicateNotTrue", 2},
	{EdslconPredicateNullRejecting, "PredicateNullRejecting", 2},
	{EdslconPredicateNot, "PredicateNot", 2},
	{EdslconSliceCompose, "SliceCompose", 6},
	{EdslconKeyAttrs, "KeyAttrs", 2},
};

const ULONG ul_num_cons = GPOS_ARRAY_SIZE(rg_con_desc);

// symbol-prefix letters, indexed by EDslSymbolKind
const CHAR rg_sym_prefix[] = {'t', 'a', 'p', 's', 'f', 'n', 'e', 'o', 'w', 'm', 'b', 'r', 'h', 'v', 'c'};
static_assert(GPOS_ARRAY_SIZE(rg_sym_prefix) == EdslsymSentinel,
	"Every DSL symbol kind needs a printable prefix");
}  // namespace

// ---------------------------------------------------------------------------
// CDSLOpKindTable
// ---------------------------------------------------------------------------

const CHAR *
CDSLOpKindTable::SzName(EDslOpKind edslop)
{
	return PdescOp(edslop)->sz_name;
}

ULONG
CDSLOpKindTable::UlChildren(EDslOpKind edslop)
{
	return PdescOp(edslop)->ul_children;
}

ULONG
CDSLOpKindTable::UlSyms(EDslOpKind edslop)
{
	return PdescOp(edslop)->ul_syms;
}

BOOL
CDSLOpKindTable::FJoin(EDslOpKind kind)
{
	return EdslopInnerJoin == kind || EdslopLeftJoin == kind ||
		   EdslopFullJoin == kind || EdslopSemiJoin == kind ||
		   EdslopAntiJoin == kind || EdslopAntiJoinNotIn == kind;
}

BOOL
CDSLOpKindTable::FApply(EDslOpKind kind)
{
	return EdslopInnerApply == kind || EdslopLeftOuterApply == kind ||
		   EdslopSemiApply == kind || EdslopAntiApply == kind ||
		   EdslopAntiApplyNotIn == kind;
}

BOOL
CDSLOpKindTable::FJoinLayout(EDslOpKind kind, ULONG count)
{
	if (EdslopFullJoin == kind || EdslopExists == kind) return 3 == count;
	if (EdslopInSubFilter == kind) return 5 == count;
	return (FJoin(kind) || FApply(kind)) && FValidSymbolCount(kind, count);
}

BOOL
CDSLOpKindTable::FValidSymbolCount(EDslOpKind kind, ULONG count)
{
	if (static_cast<ULONG>(kind) >= ul_num_ops) return false;
	if (count == UlSyms(kind)) return true;
	switch (kind)
	{
		case EdslopProj:
		case EdslopExists:
		case EdslopAntiJoinNotIn:
			return 3 == count;
		case EdslopAgg:
			return 5 == count;
		case EdslopFilter:
			return 2 == count;
		case EdslopInSubFilter:
			return 1 == count;
		case EdslopInnerJoin:
		case EdslopLeftJoin:
		case EdslopFullJoin:
			return 2 <= count && count <= 5;
		case EdslopUnion:
		case EdslopIntersect:
		case EdslopExcept:
			return 0 == count || 2 == count;
		default:
			return 0 == count && FApply(kind) && EdslopAntiApplyNotIn != kind;
	}
}

EDslSymbolKind
CDSLOpKindTable::EsymkindAt(EDslOpKind kind, ULONG index)
{
	const SDslOpDesc *desc = PdescOp(kind);
	GPOS_ASSERT(index < desc->ul_syms);
	return desc->rgesymk[index];
}

EDslSymbolKind
CDSLOpKindTable::EsymkindAt(EDslOpKind kind, ULONG index, ULONG count,
						   EDslSortDir sort)
{
	GPOS_ASSERT(FValidSymbolCount(kind, count) && index < count);
	if (EdslopProj == kind && 2 == index) return EdslsymExpr;
	if (EdslopSort == kind && EdslsortSpec == sort) return EdslsymOrder;
	if (3 == count && (FJoin(kind) || EdslopExists == kind))
		return 0 == index ? EdslsymPred : EdslsymAttrs;

	// Short forms omit the aggregate output or the join output/schema pair.
	if (EdslopAgg == kind && 5 == count && index >= 2) ++index;
	if (FJoin(kind) && 5 == count && index >= 2) index += 2;
	return EsymkindAt(kind, index);
}

COperator::EOperatorId
CDSLOpKindTable::Eopid(EDslOpKind edslop, BOOL fDistinct)
{
	if (static_cast<ULONG>(edslop) >= ul_num_ops)
	{
		return COperator::EopSentinel;
	}
	const auto *desc = PdescOp(edslop);
	return fDistinct ? desc->distinct_op : desc->op;
}

BOOL
CDSLOpKindTable::FHasPreUnnestRepresentation(EDslOpKind edslop)
{
	return EdslopExists == edslop || EdslopNotExists == edslop ||
		   EdslopInSubFilter == edslop || EdslopAny == edslop ||
		   EdslopAll == edslop;
}

BOOL
CDSLOpKindTable::FMatcherSupported(EDslOpKind edslop)
{
	return static_cast<ULONG>(edslop) < ul_num_ops &&
		   Side::Target != PdescOp(edslop)->side;
}

BOOL
CDSLOpKindTable::FInstantiatorSupported(EDslOpKind edslop)
{
	return static_cast<ULONG>(edslop) < ul_num_ops &&
		   Side::Source != PdescOp(edslop)->side;
}

BOOL
CDSLOpKindTable::FSourceRootDispatchSupported(EDslOpKind edslop,
										   BOOL fDistinct)
{
	return EdslopInput != edslop && FMatcherSupported(edslop) &&
		   COperator::EopSentinel != Eopid(edslop, fDistinct);
}

EDslOpKind
CDSLOpKindTable::Parse(const CHAR *sz_token, BOOL *pfStar,
					   EDslSortDir *pedslsort,
					   EDslAggFuncKind *pedslaggfunc, EDslSyntax syntax)
{
	GPOS_ASSERT(nullptr != sz_token);
	*pfStar = false;
	*pedslsort = EdslsortNone;
	*pedslaggfunc = EdslaggfuncUnknown;

	// Strip a trailing '*' (Proj* / Union*). WeTune sets a dedup flag for it.
	CHAR rgch[64];
	clib::Strncpy(rgch, sz_token, GPOS_ARRAY_SIZE(rgch) - 1);
	rgch[GPOS_ARRAY_SIZE(rgch) - 1] = '\0';
	ULONG ul_len = clib::Strlen(rgch);
	if (0 < ul_len && '*' == rgch[ul_len - 1])
	{
		*pfStar = true;
		rgch[ul_len - 1] = '\0';
	}

	EDslOpKind kind = EdslopSentinel;
	EDslSortDir sort = EdslsortNone;
	for (const auto &op : rg_op_desc)
	{
		if (0 == clib::Strcmp(rgch, op.sz_name))
		{
			kind = op.edslop;
			break;
		}
	}
	if (EdslopSentinel == kind)
	{
		static const struct
		{
			const CHAR *name;
			EDslOpKind kind;
			EDslSortDir sort;
			EDslAggFuncKind func;
		} variants[] = {
			{"SortAsc", EdslopSort, EdslsortAsc, EdslaggfuncUnknown},
			{"SortDesc", EdslopSort, EdslsortDesc, EdslaggfuncUnknown},
			{"SortBy", EdslopSort, EdslsortSpec, EdslaggfuncUnknown},
			{"Agg_sum", EdslopAgg, EdslsortNone, EdslaggfuncSum},
			{"Agg_average", EdslopAgg, EdslsortNone, EdslaggfuncAverage},
			{"Agg_count", EdslopAgg, EdslsortNone, EdslaggfuncCount},
			{"Agg_max", EdslopAgg, EdslsortNone, EdslaggfuncMax},
			{"Agg_min", EdslopAgg, EdslsortNone, EdslaggfuncMin},
		};
		for (const auto &variant : variants)
		{
			if (0 == clib::Strcmp(rgch, variant.name))
			{
				kind = variant.kind;
				sort = variant.sort;
				*pedslaggfunc = variant.func;
				break;
			}
		}
	}
	if (EdslopSentinel == kind && EDslSyntax::V2 != syntax)
		kind = dsllegacy::EdslopAlias(rgch);
	if (*pfStar && EdslopProj != kind && EdslopUnion != kind &&
		EdslopIntersect != kind && EdslopExcept != kind &&
		EdslaggfuncCount != *pedslaggfunc)
	{
		return EdslopSentinel;
	}
	*pedslsort = sort;
	return kind;
}

const CHAR *
CDSLOpKindTable::SzAggFuncName(EDslAggFuncKind edslaggfunc)
{
	switch (edslaggfunc)
	{
		case EdslaggfuncSum:
			return "sum";
		case EdslaggfuncAverage:
			return "average";
		case EdslaggfuncCount:
			return "count";
		case EdslaggfuncMax:
			return "max";
		case EdslaggfuncMin:
			return "min";
		default:
			return nullptr;
	}
}

CHAR
CDSLOpKindTable::WcSymPrefix(EDslSymbolKind esymk)
{
	GPOS_ASSERT(EdslsymSentinel != esymk);
	return rg_sym_prefix[esymk];
}

// ---------------------------------------------------------------------------
// CDSLConstraintKindTable
// ---------------------------------------------------------------------------

const CHAR *
CDSLConstraintKindTable::SzName(EDslConstraintKind edslcon)
{
	GPOS_ASSERT(EdslconSentinel != edslcon);
	GPOS_ASSERT(rg_con_desc[edslcon].edslcon == edslcon &&
				"EDslConstraintKind order out of sync with rg_con_desc");
	return rg_con_desc[edslcon].sz_name;
}

ULONG
CDSLConstraintKindTable::UlArity(EDslConstraintKind edslcon)
{
	GPOS_ASSERT(EdslconSentinel != edslcon);
	return rg_con_desc[edslcon].ul_arity;
}

EDslSymbolKind
CDSLConstraintKindTable::EsymkindDerivedOutput(
	EDslConstraintKind edslcon, ULONG ulPosition)
{
	switch (edslcon)
	{
		case EdslconPredicateAnd:
		case EdslconPredicateNotTrue:
		case EdslconPredicateNot:
		case EdslconPredicateNullSafeEq:
			return 0 == ulPosition ? EdslsymPred : EdslsymSentinel;
		case EdslconAttrsIntersect:
		case EdslconAttrsUnion:
		case EdslconFuncAttrs:
		case EdslconRankAttrs:
			return 0 == ulPosition ? EdslsymAttrs : EdslsymSentinel;
		case EdslconSchemaUnion:
			return 0 == ulPosition ? EdslsymSchema : EdslsymSentinel;
		case EdslconExprConcat:
			return 0 == ulPosition ? EdslsymExpr : EdslsymSentinel;
		case EdslconExprNulls:
			return 0 == ulPosition
				? EdslsymExpr
				: (2 == ulPosition ? EdslsymAttrs : EdslsymSentinel);
		case EdslconScalarOne:
		case EdslconScalarZero:
			return 0 == ulPosition ? EdslsymScalar : EdslsymSentinel;
		case EdslconSliceCompose:
			return 4 == ulPosition || 5 == ulPosition ? EdslsymScalar
													  : EdslsymSentinel;
		case EdslconOrderEmpty:
			return 0 == ulPosition ? EdslsymOrder : EdslsymSentinel;
		case EdslconBoundedRowsFrame:
			return 1 == ulPosition || 2 == ulPosition ? EdslsymScalar
													  : EdslsymSentinel;
		case EdslconRowsFrame:
			return 1 == ulPosition || 2 == ulPosition ? EdslsymFrameBound
													  : EdslsymSentinel;
		case EdslconAttrsEmpty:
		case EdslconKeyAttrs:
		case EdslconOutputAttrs:
			return 0 == ulPosition ? EdslsymAttrs : EdslsymSentinel;
		case EdslconSchemaFromAttrs:
			return 0 == ulPosition ? EdslsymSchema : EdslsymSentinel;
		case EdslconPredicateDomainSplit:
			if (1 == ulPosition || 2 == ulPosition)
			{
				return EdslsymPred;
			}
			return 3 <= ulPosition && ulPosition <= 6 ? EdslsymAttrs
													 : EdslsymSentinel;
		default:
			return EdslsymSentinel;
	}
}

EDslConstraintKind
CDSLConstraintKindTable::EdslconEquality(EDslSymbolKind esymkind)
{
	if (esymkind != EdslsymSentinel)
	{
		for (const auto &desc : rg_con_desc)
			if (desc.equality_type == esymkind)
				return desc.edslcon;
	}
	return EdslconSentinel;
}

EDslSymbolKind
CDSLConstraintKindTable::EsymkindEquality(EDslConstraintKind kind)
{
	return static_cast<ULONG>(kind) < ul_num_cons
		? rg_con_desc[kind].equality_type : EdslsymSentinel;
}

EDslConstraintKind
CDSLConstraintKindTable::Parse(const CHAR *sz_name)
{
	GPOS_ASSERT(nullptr != sz_name);
	// WeTune rewrites the legacy "Pick" prefix to "Attrs" for backward compat
	// (ConstraintImpl.parse: fields[0].replace("Pick","Attrs")). Handle
	// "PickSub"->"AttrsSub" and "PickEq"->"AttrsEq" by canonicalising first.
	CHAR rgch[64];
	if (0 == clib::Strncmp(sz_name, "Pick", 4))
	{
		clib::Strncpy(rgch, "Attrs", 6);
		clib::Strncpy(rgch + 5, sz_name + 4, GPOS_ARRAY_SIZE(rgch) - 6);
		rgch[GPOS_ARRAY_SIZE(rgch) - 1] = '\0';
		sz_name = rgch;
	}
	for (ULONG ul = 0; ul < ul_num_cons; ul++)
	{
		if (0 == clib::Strcmp(sz_name, rg_con_desc[ul].sz_name))
		{
			return rg_con_desc[ul].edslcon;
		}
	}
	return EdslconSentinel;
}

BOOL
CDSLConstraintKindTable::FCheckerSupported(EDslConstraintKind edslcon)
{
	switch (edslcon)
	{
		case EdslconAttrsSub:
		case EdslconUnique:
		case EdslconNotNull:
		case EdslconReference:
		case EdslconErrorFree:
		case EdslconDeterministic:
		case EdslconExprConcat:
		case EdslconExprNulls:
		case EdslconTableShared:
		case EdslconPredicateNotTrue:
		case EdslconPredicateNot:
		case EdslconPredicateNullRejecting:
		case EdslconDepsDisjoint:
		case EdslconExprSplit:
		case EdslconAttrsIntersect:
		case EdslconPredicateFalse:
		case EdslconScalarOne:
		case EdslconSliceCompose:
		case EdslconScalarZero:
		case EdslconAttrsEmpty:
		case EdslconAttrsNonEmpty:
		case EdslconPredicateAnd:
		case EdslconAttrsUnion:
		case EdslconSchemaUnion:
		case EdslconMinimalGrouping:
		case EdslconCorrelationEquality:
		case EdslconCumulativeFrame:
		case EdslconFullPartitionFrame:
		case EdslconBoundedRowsFrame:
		case EdslconRowsFrame:
		case EdslconKeyAttrs:
		case EdslconOutputAttrs:
		case EdslconSchemaFromAttrs:
		case EdslconPredicateDomainSplit:
		case EdslconFuncAttrs:
		case EdslconNullOnEmpty:
		case EdslconEmptyInputCompensation:
		case EdslconPredicateNullSafeEq:
		case EdslconOrderEmpty:
		case EdslconRankAttrs:
			return true;
		default:
			return EdslsymSentinel != EsymkindEquality(edslcon);
	}
}
