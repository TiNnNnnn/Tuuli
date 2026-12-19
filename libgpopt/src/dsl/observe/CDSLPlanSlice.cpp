// Convert an addressed relational subtree into a template and validate it
// with the same parser and matcher used for rule application.
#include "gpopt/dsl/CDSLPlanTemplate.h"

#include <algorithm>
#include <charconv>
#include <set>
#include <unordered_map>
#include <utility>

#include "CDSLPlanText.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/io/COstreamString.h"
#include "gpos/string/CWStringDynamic.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/dsl/CDSLRuleParser.h"
#include "gpopt/operators/CExpression.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarBooleanTest.h"

using namespace gpopt;
using dslplan::SymbolText;

namespace
{
BOOL
FPathWithin(const std::string &path, const std::string &root)
{
	return path == root ||
		(path.size() > root.size() && 0 == path.compare(0, root.size(), root) &&
		 '/' == path[root.size()]);
}

// Resolve only the requested paths. Siblings share the same ordered child list,
// including any subqueries reached through scalar nodes.
const CExpression *
PexprSelection(const CExpression *expr, const std::string &root_path,
			   const std::vector<std::string> &cut_paths,
			   std::set<std::string> &cuts, std::string *error)
{
	std::unordered_map<const CExpression *, std::vector<const CExpression *>> children;
	auto resolve = [&](const std::string &path) -> const CExpression * {
		if (path.empty() || path[0] != 'r')
			return nullptr;
		const CExpression *node = expr;
		const char *end = path.data() + path.size();
		for (const char *pos = path.data() + 1; pos < end;)
		{
			if (*pos++ != '/' || pos == end)
				return nullptr;
			size_t index;
			const auto parsed = std::from_chars(pos, end, index);
			if (parsed.ec != std::errc() || (*pos == '0' && parsed.ptr != pos + 1))
				return nullptr;
			auto [it, inserted] = children.try_emplace(node);
			if (inserted)
				it->second = CDSLPlanTemplate::RelationalChildren(node);
			if (index >= it->second.size())
				return nullptr;
			node = it->second[index];
			pos = parsed.ptr;
		}
		return node;
	};
	auto reject = [error](const std::string &message) -> const CExpression * {
		if (nullptr != error)
			*error = message;
		return nullptr;
	};
	const CExpression *root = resolve(root_path);
	if (nullptr == root)
		return reject("root path does not exist");
	for (const auto &cut : cut_paths)
	{
		if (nullptr == resolve(cut))
			return reject("cut path does not exist: " + cut);
		if (!FPathWithin(cut, root_path))
			return reject("cut path is outside selected root: " + cut);
		if (!cuts.insert(cut).second)
			return reject("duplicate cut path: " + cut);
	}
	// Descendants immediately follow their ancestor in canonical path order.
	const auto nested = [](const std::string &parent, const std::string &next) {
		return FPathWithin(next, parent);
	};
	if (std::adjacent_find(cuts.begin(), cuts.end(), nested) != cuts.end())
		return reject("cut paths must form an antichain");
	if (nullptr != error)
		error->clear();
	return root;
}

EDslOpKind
CanonicalKind(const CExpression *expr, BOOL *distinct)
{
	*distinct = false;
	switch (expr->Pop()->Eopid())
	{
		case COperator::EopLogicalSelect: return EdslopFilter;
		case COperator::EopLogicalProject:
			if (2 != expr->Arity()) return EdslopSentinel;
			if (CDSLExprListUtils::FComputeList((*expr)[1], (*expr)[0])) return EdslopCompute;
			return CDSLExprListUtils::FSetProjectList((*expr)[1], (*expr)[0])
				? EdslopProjectSet : EdslopSentinel;
		case COperator::EopLogicalGbAgg:
			if (2 == expr->Arity() && 0 == (*expr)[1]->Arity() &&
				0 != CLogicalGbAgg::PopConvert(expr->Pop())->Pdrgpcr()->Size() &&
				COperator::EgbaggtypeGlobal ==
					CLogicalGbAgg::PopConvert(expr->Pop())->Egbaggtype())
			{
				*distinct = true;
				return EdslopProj;
			}
			return EdslopAgg;
		case COperator::EopLogicalGbAggDeduplicate: return EdslopAgg;
		case COperator::EopLogicalSequenceProject:
			return CLogicalSequenceProject::PopConvert(expr->Pop())->FHasFrameSpecs()
				? EdslopWindowFrame : EdslopWindowRows;
		case COperator::EopLogicalInnerJoin: return EdslopInnerJoin;
		case COperator::EopLogicalLeftOuterJoin: return EdslopLeftJoin;
		case COperator::EopLogicalFullOuterJoin: return EdslopFullJoin;
		case COperator::EopLogicalLeftSemiJoin: return EdslopSemiJoin;
		case COperator::EopLogicalLeftSemiApply:
		case COperator::EopLogicalLeftSemiCorrelatedApply: return EdslopSemiApply;
		case COperator::EopLogicalLeftAntiSemiJoin: return EdslopAntiJoin;
		case COperator::EopLogicalLeftAntiSemiApply:
		case COperator::EopLogicalLeftAntiSemiCorrelatedApply: return EdslopAntiApply;
		case COperator::EopLogicalLeftAntiSemiJoinNotIn: return EdslopAntiJoinNotIn;
		case COperator::EopLogicalLeftAntiSemiApplyNotIn: return EdslopAntiApplyNotIn;
		case COperator::EopLogicalInnerApply:
		case COperator::EopLogicalInnerCorrelatedApply: return EdslopInnerApply;
		case COperator::EopLogicalLeftOuterApply:
		case COperator::EopLogicalLeftOuterCorrelatedApply: return EdslopLeftOuterApply;
		case COperator::EopLogicalUnion:
			*distinct = true;
			return EdslopUnion;
		case COperator::EopLogicalUnionAll: return EdslopUnion;
		case COperator::EopLogicalIntersect:
			*distinct = true;
			return EdslopIntersect;
		case COperator::EopLogicalIntersectAll: return EdslopIntersect;
		case COperator::EopLogicalDifference:
			*distinct = true;
			return EdslopExcept;
		case COperator::EopLogicalDifferenceAll: return EdslopExcept;
		case COperator::EopLogicalMaxOneRow: return EdslopMaxOneRow;
		case COperator::EopLogicalCTEAnchor: return EdslopCTEAnchor;
		default: return EdslopSentinel;
	}
}

struct SSliceState
{
	ULONG m_counts[EdslsymSentinel] = {};
	ULONG m_symbolId = 0;
	size_t m_cutCount = 0;
};

CDSLOp *
PopOperator(CMemoryPool *mp, EDslOpKind kind, BOOL distinct,
	EDslSortDir sort, CDSLOpArray *children, SSliceState &state)
{
	CDSLSymbolArray *symbols = GPOS_NEW(mp) CDSLSymbolArray(mp);
	// Inner/outer/full Join have several compatible wire forms.  The complete
	// predicate form is the only one that losslessly describes both equality-only
	// and residual predicates without inspecting their shape.
	const BOOL predicate_join = EdslopInnerJoin == kind || EdslopLeftJoin == kind ||
		EdslopFullJoin == kind;
	const EDslSymbolKind join_symbols[] = {
		EdslsymPred, EdslsymAttrs, EdslsymAttrs};
	const ULONG symbol_count = predicate_join ? GPOS_ARRAY_SIZE(join_symbols)
		: CDSLOpKindTable::UlSyms(kind);
	for (ULONG i = 0; i < symbol_count; ++i)
	{
		const EDslSymbolKind symbol_kind = predicate_join
			? join_symbols[i]
			: (EdslopSort == kind && EdslsortSpec == sort
				? EdslsymOrder
				: CDSLOpKindTable::EsymkindAt(kind, i));
		const std::string name(1, CDSLOpKindTable::WcSymPrefix(symbol_kind));
		const std::string indexed = name + std::to_string(state.m_counts[symbol_kind]++);
		symbols->Append(GPOS_NEW(mp) CDSLSymbol(mp, symbol_kind,
			indexed.c_str(), state.m_symbolId++, EdslsideSource));
	}
	return GPOS_NEW(mp) CDSLOp(mp, kind, distinct, sort,
		EdslaggfuncUnknown, symbols, children);
}

CDSLOp *
PopSlice(CMemoryPool *mp, const CExpression *expr, const std::string &path,
	const std::set<std::string> &cuts, SSliceState &state, std::string *error)
{
	GPOS_CHECK_STACK_SIZE;
	const BOOL cut = cuts.count(path) != 0;
	if (cut)
		++state.m_cutCount;
	const auto relational = cut ? std::vector<const CExpression *>{}
								: CDSLPlanTemplate::RelationalChildren(expr);
	if (relational.empty())
		return PopOperator(mp, EdslopInput, false, EdslsortNone,
			GPOS_NEW(mp) CDSLOpArray(mp), state);
	if (COperator::EopLogicalLimit == expr->Pop()->Eopid())
	{
		CDSLMatchView::SOrderLimit view;
		if (1 != relational.size() ||
			!CDSLMatchView::FOrderLimit(const_cast<CExpression *>(expr), &view))
		{
			*error = "no canonical DSL view for " + path + " (" +
				expr->Pop()->SzId() + ")";
			return nullptr;
		}
		CDSLOp *child = PopSlice(mp, relational[0], path + "/0", cuts, state, error);
		if (nullptr == child)
			return nullptr;

		if (!view.m_pos->IsEmpty())
		{
			// Capture the complete order, including NULL placement and comparator
			// identity. SortBy also composes with typed expression bindings.
			CDSLOpArray *sort_children = GPOS_NEW(mp) CDSLOpArray(mp);
			sort_children->Append(child);
			child = PopOperator(mp, EdslopSort, false, EdslsortSpec,
				sort_children, state);
		}
		if (!view.m_fHasLimit)
		{
			if (!view.m_pos->IsEmpty())
				return child;
			child->Release();
			*error = "empty LogicalLimit has no DSL view at " + path;
			return nullptr;
		}
		CDSLOpArray *limit_children = GPOS_NEW(mp) CDSLOpArray(mp);
		limit_children->Append(child);
		return PopOperator(mp, EdslopLimit, false, EdslsortNone,
			limit_children, state);
	}
	BOOL distinct = false;
	const EDslOpKind kind = CanonicalKind(expr, &distinct);
	if (EdslopSentinel == kind)
	{
		*error = "no canonical DSL view for " + path + " (" + expr->Pop()->SzId() + ")";
		return nullptr;
	}
	const ULONG arity = CDSLOpKindTable::UlChildren(kind);
	const BOOL exact = COperator::EopLogicalSequenceProject == expr->Pop()->Eopid() ||
		EdslopIntersect == kind || EdslopExcept == kind;
	if (relational.size() < arity || (exact && relational.size() != arity))
	{
		*error = "canonical DSL arity mismatch at " + path;
		return nullptr;
	}
	const ULONG child_count = EdslopUnion == kind ? relational.size() : arity;
	CAutoRef<CDSLOpArray> children(GPOS_NEW(mp) CDSLOpArray(mp));
	for (ULONG i = 0; i < child_count; ++i)
	{
		CDSLOp *child = PopSlice(mp, relational[i], path + "/" +
			std::to_string(i), cuts, state, error);
		if (nullptr == child)
			return nullptr;
		children->Append(child);
	}
	// Fold a native n-ary Union from the right. Only the root removes duplicates.
	while (EdslopUnion == kind && children->Size() > 2)
	{
		CDSLOpArray *pair = GPOS_NEW(mp) CDSLOpArray(mp);
		CDSLOp *right = children->RemoveLast();
		pair->Append(children->RemoveLast());
		pair->Append(right);
		children->Append(PopOperator(mp, kind, false, EdslsortNone, pair, state));
	}
	if (EdslopFilter == kind && relational.size() > 1)
	{
		// Each existential/quantified candidate sees the same two children.
		// The scalar Filter fallback keeps only the outer child's bindings.
		SSliceState nested = state;
		CDSLOp *inner = PopSlice(mp, relational[1], path + "/1", cuts, nested, error);
		if (nullptr == inner)
			return nullptr;
		CAutoRef<CDSLOpArray> pair(GPOS_NEW(mp) CDSLOpArray(mp));
		(*children)[0]->AddRef();
		pair->Append((*children)[0]);
		pair->Append(inner);
		for (const auto candidate : {EdslopExists, EdslopNotExists, EdslopAny, EdslopAll})
		{
			SSliceState trial = nested;
			CDSLMatcher matcher(mp);
			pair->AddRef();
			CAutoRef<CDSLOp> op(PopOperator(mp, candidate, false, EdslsortNone, pair.Value(), trial));
			CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
			if (matcher.FMatch(op.Value(), const_cast<CExpression *>(expr), model.Value()))
			{
				state = trial;
				return op.Reset();
			}
		}
	}
	return PopOperator(mp, kind, distinct, EdslsortNone, children.Reset(), state);
}

std::string
TemplateText(CMemoryPool *mp, const CDSLOp *op, BOOL print_children = true)
{
	CWStringDynamic printed(mp);
	COstreamString os(&printed);
	op->OsPrint(os, print_children);
	return dslplan::Text(mp, printed.GetBuffer());
}

std::string
ValueTemplate(CMemoryPool *mp, const CExpression *expr, ULONG *symbol_counts,
	BOOL *expanded);

std::string
PredicateTemplate(CMemoryPool *mp, const CExpression *expr, ULONG *symbol_counts,
	BOOL *expanded)
{
	GPOS_CHECK_STACK_SIZE;
	const BOOL negated_exists = COperator::EopScalarSubqueryNotExists == expr->Pop()->Eopid();
	if ((COperator::EopScalarSubqueryAny == expr->Pop()->Eopid() ||
		 COperator::EopScalarSubqueryAll == expr->Pop()->Eopid()) && 2 == expr->Arity())
	{
		*expanded = true;
		const std::string head = "c" + std::to_string(symbol_counts[EdslsymCompareHead]++);
		const std::string arguments = "Args(" + ValueTemplate(mp, (*expr)[1], symbol_counts, expanded) + ",Args())";
		const std::string output = "a" + std::to_string(symbol_counts[EdslsymAttrs]++);
		const std::string query = "t" + std::to_string(symbol_counts[EdslsymTable]++);
		return std::string(COperator::EopScalarSubqueryAny == expr->Pop()->Eopid() ? "Any(" : "All(") +
			head + ',' + arguments + ',' + output + ',' + query + ')';
	}
	if ((COperator::EopScalarSubqueryExists == expr->Pop()->Eopid() || negated_exists) &&
		1 == expr->Arity() && (*expr)[0]->Pop()->FLogical())
	{
		*expanded = true;
		const std::string exists = "Exists(t" + std::to_string(symbol_counts[EdslsymTable]++) + ')';
		return negated_exists ? "Not(" + exists + ')' : exists;
	}
	if (((COperator::EopScalarIf == expr->Pop()->Eopid() && 3 == expr->Arity()) ||
		(COperator::EopScalarIdent == expr->Pop()->Eopid() && 0 == expr->Arity()) ||
		(COperator::EopScalarSubquery == expr->Pop()->Eopid() && 1 == expr->Arity()) ||
		CDSLMatchView::FScalarCall(expr)) &&
		IMDType::EtiBool == COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(
			CScalar::PopConvert(expr->Pop())->MdidType())->GetDatumType())
	{
		*expanded = true;
		return "ValueBool(" + ValueTemplate(mp, expr, symbol_counts, expanded) + ')';
	}
	CColRefArray *left = nullptr;
	CColRefArray *right = nullptr;
	if (CDSLMatchView::FNullSafeEqColumns(mp, expr, &left, &right))
	{
		left->Release();
		right->Release();
		*expanded = true;
		const ULONG first = symbol_counts[EdslsymAttrs]++;
		const ULONG second = symbol_counts[EdslsymAttrs]++;
		return "NullSafeEq(a" + std::to_string(first) + ",a" +
			std::to_string(second) + ')';
	}
	const BOOL is_not = 1 == expr->Arity() &&
		CUtils::FScalarBoolOp(const_cast<CExpression *>(expr), CScalarBoolOp::EboolopNot);
	const BOOL is_not_true = 1 == expr->Arity() &&
		COperator::EopScalarBooleanTest == expr->Pop()->Eopid() &&
		CScalarBooleanTest::EbtIsNotTrue == CScalarBooleanTest::PopConvert(expr->Pop())->Ebt();
	const BOOL is_and = 2 == expr->Arity() &&
		CUtils::FScalarBoolOp(const_cast<CExpression *>(expr), CScalarBoolOp::EboolopAnd);
	const BOOL is_or = 2 == expr->Arity() &&
		CUtils::FScalarBoolOp(const_cast<CExpression *>(expr), CScalarBoolOp::EboolopOr);
	if (!is_not && !is_not_true && !is_and && !is_or)
		return "p" + std::to_string(symbol_counts[EdslsymPred]++);
	*expanded = true;
	std::string result = is_not ? "Not(" : is_not_true ? "NotTrue(" : is_and ? "And(" : "Or(";
	for (ULONG i = 0; i < expr->Arity(); ++i)
	{
		if (i)
			result += ',';
		result += PredicateTemplate(mp, (*expr)[i], symbol_counts, expanded);
	}
	return result + ')';
}

std::string
ValueTemplate(CMemoryPool *mp, const CExpression *expr, ULONG *symbol_counts,
	BOOL *expanded)
{
	GPOS_CHECK_STACK_SIZE;
	if (COperator::EopScalarIdent == expr->Pop()->Eopid() && 0 == expr->Arity())
	{
		*expanded = true;
		return "Column(a" + std::to_string(symbol_counts[EdslsymAttrs]++) + ')';
	}
	if (COperator::EopScalarSubquery == expr->Pop()->Eopid() && 1 == expr->Arity())
	{
		*expanded = true;
		const std::string output = "a" + std::to_string(symbol_counts[EdslsymAttrs]++);
		return "Subquery(" + output + ",t" + std::to_string(symbol_counts[EdslsymTable]++) + ')';
	}
	if (CDSLMatchView::FScalarCall(expr))
	{
		*expanded = true;
		std::string result = "Call(h" + std::to_string(symbol_counts[EdslsymCallHead]++) + ',';
		for (ULONG i = 0; i < expr->Arity(); ++i)
			result += "Args(" + ValueTemplate(mp, (*expr)[i], symbol_counts, expanded) + ',';
		result += "Args()";
		result.append(expr->Arity() + 1, ')');
		return result;
	}
	if (COperator::EopScalarIf == expr->Pop()->Eopid() && 3 == expr->Arity())
	{
		// Keep the ordered, lazy arms explicit. Unknown leaves remain captures.
		std::string result = "Case(" + PredicateTemplate(mp, (*expr)[0], symbol_counts, expanded);
		for (ULONG i = 1; i < 3; ++i)
			result += ',' + ValueTemplate(mp, (*expr)[i], symbol_counts, expanded);
		return result + ')';
	}
	const auto *type = COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(
		CScalar::PopConvert(expr->Pop())->MdidType());
	if (IMDType::EtiBool == type->GetDatumType())
		return "BoolValue(" + PredicateTemplate(mp, expr, symbol_counts, expanded) + ')';
	return "n" + std::to_string(symbol_counts[EdslsymScalar]++);
}

// Follow the selected relational frontier, never inspect inside an Input cut.
// Unsupported scalar subtrees stay opaque occurrences, not guessed semantics.
BOOL
FExpressionTemplate(CMemoryPool *mp, const CDSLOp *op,
	const CExpression *expr, ULONG *symbol_counts, BOOL *expanded, std::string *text)
{
	GPOS_CHECK_STACK_SIZE;
	if (EdslopInput == op->Edslop())
	{
		*text = TemplateText(mp, op);
		return true;
	}
	if (COperator::EopLogicalLimit == expr->Pop()->Eopid())
	{
		CDSLMatchView::SOrderLimit view;
		if (!CDSLMatchView::FOrderLimit(const_cast<CExpression *>(expr), &view))
			return false;
		const CDSLOp *child = op;
		std::string prefix;
		ULONG wrappers = 0;
		// Consume exactly this fused node's wrappers, not a nested native Limit.
		for (const EDslOpKind kind : {EdslopLimit, EdslopSort})
		{
			if (kind == EdslopLimit ? !view.m_fHasLimit : view.m_pos->IsEmpty())
				continue;
			if (child->Edslop() != kind || child->UlChildren() != 1)
				return false;
			prefix += TemplateText(mp, child, false) + "(";
			child = (*child)[0];
			++wrappers;
		}
		if (0 == wrappers)
			return false;
		std::string input;
		if (!FExpressionTemplate(mp, child, view.m_pexprChild, symbol_counts, expanded, &input))
			input = TemplateText(mp, child);
		*text = prefix + input + std::string(wrappers, ')');
		return true;
	}
	const EDslOpKind kind = op->Edslop();
	const BOOL apply = EdslopInnerApply == kind || EdslopLeftOuterApply == kind ||
		EdslopSemiApply == kind || EdslopAntiApply == kind;
	const BOOL join = EdslopInnerJoin == kind || EdslopLeftJoin == kind ||
		EdslopFullJoin == kind || EdslopSemiJoin == kind || EdslopAntiJoin == kind || apply;
	const BOOL project = EdslopCompute == kind;
	const BOOL expand_scalar = join || project || EdslopFilter == kind;
	BOOL distinct = false;
	if (CanonicalKind(expr, &distinct) != kind)
		return false;
	const ULONG children = op->UlChildren();
	if (expand_scalar && children + 1 != expr->Arity())
		return false;
	if (!expand_scalar)
	{
		// Only traverse a one-to-one native/canonical frontier. Fused or folded
		// views need their own mapping; do not infer it from matching op names.
		const auto relational = CDSLPlanTemplate::RelationalChildren(expr);
		if (relational.size() != children)
			return false;
		for (ULONG i = 0; i < children; ++i)
			if (relational[i] != (*expr)[i])
				return false;
	}
	BOOL local = false;
	if (expand_scalar)
	{
		CColRefSet *available = GPOS_NEW(mp) CColRefSet(mp);
		for (ULONG i = 0; i < children; ++i)
			available->Union((*expr)[i]->DeriveOutputColumns());
		local = available->ContainsAll((*expr)[children]->DeriveUsedColumns());
		available->Release();
		if (!local && EdslopFilter != kind && !project)
			return false;
	}
	std::string inputs;
	for (ULONG i = 0; i < children; ++i)
	{
		std::string child;
		// Missing scalar expansion for a child is not a reason to hide the
		// parent's expressions. Keep its canonical relational view intact;
		// FSlice validates the complete mixed template with the real matcher.
		if (!FExpressionTemplate(mp, (*op)[i], (*expr)[i], symbol_counts, expanded, &child))
			child = TemplateText(mp, (*op)[i]);
		if (i)
			inputs += ',';
		inputs += child;
	}
	if (!expand_scalar)
	{
		*text = TemplateText(mp, op, false);
		if (0 < children)
			*text += "(" + inputs + ")";
		return true;
	}
	if (project)
	{
		// LogicalProject appends definitions while retaining its input columns.
		// Expanding its values must preserve Compute, not turn it into SELECT.
		// Outer references are valid; FSlice's production matcher checks fresh
		// outputs and sibling independence, and captures the original scope.
		// Unsupported value internals remain typed scalar captures, not guesses.
		std::string list;
		for (ULONG i = 0; i < (*expr)[1]->Arity(); ++i)
		{
			const CExpression *item = (*(*expr)[1])[i];
			if (COperator::EopScalarProjectElement != item->Pop()->Eopid() || 1 != item->Arity())
				return false;
			const CExpression *value = (*item)[0];
			list += "Item(" + ValueTemplate(mp, value, symbol_counts, expanded);
			list += ",a" + std::to_string(symbol_counts[EdslsymAttrs]++) + ',';
		}
		// Keep the slice width-polymorphic: this capture binds any remaining
		// items. A caller can close the list explicitly with Item().
		list += SymbolText(mp, (*op->Pdrgpsym())[0]);
		list.append((*expr)[1]->Arity(), ')');
		*text = "Compute<" + list + " " + SymbolText(mp, (*op->Pdrgpsym())[1]) + " " +
			SymbolText(mp, (*op->Pdrgpsym())[2]) + ">(" + inputs + ")";
		*expanded = true;
		return true;
	}
	*text = std::string(CDSLOpKindTable::SzName(kind)) + "<" +
		PredicateTemplate(mp, (*expr)[children], symbol_counts, expanded);
	const ULONG dependencies = apply ? 3 : EdslopFilter == kind && !local ? 2 : children;
	for (ULONG i = 1; i <= dependencies; ++i)
		*text += " " + SymbolText(mp, (*op->Pdrgpsym())[i]);
	*text += ">(" + inputs + ")";
	return true;
}

}  // namespace

BOOL
CDSLPlanTemplate::FValidateSelection(
	const CExpression *expr, const std::string &root_path,
	const std::vector<std::string> &cut_paths, std::string *error)
{
	GPOS_ASSERT(nullptr != expr);
	std::set<std::string> cuts;
	return nullptr != PexprSelection(expr, root_path, cut_paths, cuts, error);
}

BOOL
CDSLPlanTemplate::FSlice(
	CMemoryPool *mp, CExpression *expr, const std::string &root_path,
	const std::vector<std::string> &cut_paths, std::string *dsl,
	std::string *error, std::string *source_bindings)
{
	GPOS_ASSERT(nullptr != mp && nullptr != expr && nullptr != dsl && nullptr != error);
	if (nullptr != source_bindings) source_bindings->clear();
	std::set<std::string> cuts;
	CExpression *root = const_cast<CExpression *>(
		PexprSelection(expr, root_path, cut_paths, cuts, error));
	if (nullptr == root)
		return false;
	SSliceState state;
	CAutoRef<CDSLOp> source(PopSlice(mp, root, root_path, cuts, state, error));
	if (nullptr == source.Value())
		return false;
	if (state.m_cutCount != cuts.size())
	{
		*error = "a cut path is not represented by the canonical DSL view";
		return false;
	}
	std::string expression_template;
	BOOL expanded = false;
	if (FExpressionTemplate(mp, source.Value(), root, state.m_counts,
		&expanded, &expression_template) && expanded)
	{
		// A temporary carrier rule exercises the real parser and matcher. It is
		// not an equivalence claim, is never registered and is never instantiated.
		const CDSLOp *input = source.Value();
		while (0 != input->UlChildren())
			input = (*input)[0];
		GPOS_ASSERT(EdslopInput == input->Edslop());
		const std::string target = "t" + std::to_string(state.m_counts[EdslsymTable]);
		const std::string carrier = expression_template + "|Input<" + target +
			">|" + target + " := " + SymbolText(mp, (*input->Pdrgpsym())[0]);
		CWStringDynamic parse_error(mp);
		CAutoRef<CDSLRule> rule(CDSLRuleParser::PdslruleParse(mp, carrier.c_str(), nullptr, &parse_error));
		CDSLModel *model = nullptr;
		CDSLMatcher matcher(mp, rule.Value());
		const BOOL matched = nullptr != rule.Value() && matcher.FMatchSource(root, &model);
		CAutoRef<CDSLModel> captures(model);
		if (!matched)
		{
			*error = "expression template failed production parser/matcher validation";
			return false;
		}
		if (nullptr != source_bindings)
			*source_bindings = MatchedSourceBindings(rule.Value(), captures.Value());
		*dsl = std::move(expression_template);
		error->clear();
		return true;
	}
	CAutoRef<CDSLModel> model(GPOS_NEW(mp) CDSLModel(mp));
	CDSLMatcher matcher(mp);
	if (!matcher.FMatch(source.Value(), root, model.Value()))
	{
		*error = "canonical DSL view does not match selected source";
		return false;
	}
	if (nullptr != source_bindings)
		*source_bindings = dslplan::TemplateBindings(source.Value(), model.Value());
	*dsl = TemplateText(mp, source.Value());
	error->clear();
	return true;
}
