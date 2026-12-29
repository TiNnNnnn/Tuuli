//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLInstantiatorColumns.cpp
// Column identity, projection remapping and comparison repair shared by builders.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLInstantiator.h"
#include "CDSLInstantiatorUtils.h"
#include "../CDSLExpressionTree.h"

#include <algorithm>

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarIdent.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace gpopt
{
namespace dslinstantiator
{
BOOL
FValidCapturedScope(const CDSLModel *model, CExpression *input, CExpression *value)
{
	// Captured values do not authorize new parameters or shadowing of old ones.
	const CColRefSet *parameters = model->PcrsSourceOuter();
	CColRefSetIter used(*value->DeriveUsedColumns());
	while (used.Advance())
	{
		const BOOL local = input->DeriveOutputColumns()->FMember(used.Pcr());
		const BOOL parameter = nullptr != parameters && parameters->FMember(used.Pcr());
		if (local == parameter) return false;
	}
	return true;
}

BOOL
FColSetContainsArray(const CColRefSet *pcrs,
					 const CColRefArray *pdrgpcr)
{
	for (ULONG ul = 0; ul < pdrgpcr->Size(); ul++)
	{
		if (!pcrs->FMember((*pdrgpcr)[ul]))
		{
			return false;
		}
	}
	return true;
}

// Dependency vectors denote sets. The common single-column pair needs no bitset.
BOOL
FExactDependencies(CMemoryPool *mp, const CColRefSet *used,
				   const CColRefArray *first, const CColRefArray *second)
{
	if (first->Size() <= 1 && (!second || second->Size() <= 1))
	{
		const auto *a = first->Size() ? (*first)[0] : nullptr;
		const auto *b = second && second->Size() ? (*second)[0] : nullptr;
		const ULONG count = (a != nullptr) + (b && (!a || a->Id() != b->Id()));
		return used->Size() == count && (!a || used->FMember(a)) && (!b || used->FMember(b));
	}
	CAutoRef<CColRefSet> declared(GPOS_NEW(mp) CColRefSet(mp));
	declared->Include(first);
	if (second) declared->Include(second);
	return declared->Equals(used);
}

BOOL
FMapInputs(CMemoryPool *mp, UlongToColRefMap *mapping, std::initializer_list<SInputColumns> inputs,
		   BOOL *rebuildComparisons)
{
	if (rebuildComparisons) *rebuildComparisons = false;
	for (const auto &[source, target] : inputs)
	{
		if (!source || !target || source->Size() != target->Size()) return false;
		for (ULONG i = 0; i < source->Size(); ++i)
		{
			auto *from = (*source)[i];
			auto *to = (*target)[i];
			if (from == to) continue;
			if (!rebuildComparisons && !FSameColumnType(from, to)) return false;
			if (rebuildComparisons && !from->RetrieveType()->MDId()->Equals(to->RetrieveType()->MDId()))
				*rebuildComparisons = true;
			const ULONG id = from->Id();
			if (auto *previous = mapping->Find(&id))
			{
				if (previous != to) return false;
			}
			else
				mapping->InsertUnique(GPOS_NEW(mp) ULONG(id), to);
		}
	}

	// PcrRemap expects identities to be absent. A preserved column still
	// forbids a conflicting rename anywhere in the same predicate.
	for (const auto &[source, target] : inputs)
		for (ULONG i = 0; i < source->Size(); ++i)
			if ((*source)[i] == (*target)[i])
			{
				const ULONG id = (*source)[i]->Id();
				if (mapping->Find(&id)) return false;
			}
	return true;
}

// Rebuild only changed paths. Keeping an unchanged subquery's Memo identity
// prevents native splitting from adding another Local stage to Global(Local).
template <class RewriteChild, class RewriteOp>
static CExpression *
PexprRewriteNode(CMemoryPool *mp, CExpression *source, const RewriteChild &rewriteChild,
				 const RewriteOp &rewriteOp)
{
	CAutoRef<CExpressionArray> children;
	for (ULONG i = 0; i < source->Arity(); ++i)
	{
		CAutoRef<CExpression> child(rewriteChild((*source)[i]));
		if (!child.Value()) return nullptr;
		if (!children.Value())
		{
			if (child.Value() == (*source)[i]) continue;
			children = GPOS_NEW(mp) CExpressionArray(mp, source->Arity());
			for (ULONG j = 0; j < i; ++j)
			{
				(*source)[j]->AddRef();
				children->Append((*source)[j]);
			}
		}
		children->Append(child.Reset());
	}

	CAutoRef<COperator> op(rewriteOp(source->Pop()));
	if (children.Value()) return GPOS_NEW(mp) CExpression(mp, op.Reset(), children.Reset());
	if (op.Value() == source->Pop() || op->Matches(source->Pop()))
	{
		source->AddRef();
		return source;
	}
	return dsltree::PexprWithOperator(mp, source, op.Reset());
}

CExpression *
PexprRemapPredicate(CMemoryPool *mp, CExpression *expr, UlongToColRefMap *mapping)
{
	GPOS_CHECK_STACK_SIZE;
	if (!mapping->Size())
	{
		expr->AddRef();
		return expr;
	}
	return PexprRewriteNode(mp, expr,
		[&](CExpression *child) { return PexprRemapPredicate(mp, child, mapping); },
		[&](COperator *op) { return op->PopCopyWithRemappedColumns(mp, mapping, false); });
}

// Remapping identifiers preserves comparison metadata. Re-resolve it after
// type changes, except for subtrees already retained from the source Memo.
static CExpression *
PexprRebuildComparisons(CMemoryPool *mp, CExpression *expr)
{
	GPOS_CHECK_STACK_SIZE;
	if (expr->Pgexpr())
	{
		expr->AddRef();
		return expr;
	}
	if (COperator::EopScalarCmp == expr->Pop()->Eopid())
	{
		if (2 != expr->Arity()) return nullptr;
		const auto kind = CScalarCmp::PopConvert(expr->Pop())->ParseCmpType();
		if (IMDType::EcmptOther <= kind) return nullptr;
		CAutoRef<CExpression> lhs(PexprRebuildComparisons(mp, (*expr)[0]));
		if (!lhs.Value()) return nullptr;
		CAutoRef<CExpression> rhs(PexprRebuildComparisons(mp, (*expr)[1]));
		if (!rhs.Value()) return nullptr;
		return CUtils::PexprScalarCmp(mp, lhs.Reset(), rhs.Reset(), kind);
	}
	return PexprRewriteNode(mp, expr,
		[&](CExpression *child) { return PexprRebuildComparisons(mp, child); },
		[](COperator *op) { op->AddRef(); return op; });
}

CExpression *
PexprRemapPredicateInputs(CMemoryPool *mp, CExpression *predicate,
						  std::initializer_list<SInputColumns> inputs)
{
	if (std::all_of(inputs.begin(), inputs.end(), [](const SInputColumns &port) {
			return port.source && port.target &&
				(port.source == port.target || port.source->Equals(port.target));
		}))
	{
		predicate->AddRef();
		return predicate;
	}

	BOOL rebuild;
	CAutoRef<UlongToColRefMap> mapping(GPOS_NEW(mp) UlongToColRefMap(mp));
	if (!FMapInputs(mp, mapping.Value(), inputs, &rebuild)) return nullptr;
	CAutoRef<CExpression> result(PexprRemapPredicate(mp, predicate, mapping.Value()));
	return rebuild ? PexprRebuildComparisons(mp, result.Value()) : result.Reset();
}
}  // namespace dslinstantiator
}  // namespace gpopt

CColRef *
CDSLInstantiator::PcrMapToTarget(const CDSLOp *popTarget,
								 CExpression *pexprTarget,
								 CColRef *pcrSource,
								 const CDSLModel *pmodel, ULONG before) const
{
	CColRefSet *output = pexprTarget->DeriveOutputColumns();
	if (output->FMember(pcrSource))
	{
		return pcrSource;
	}

	// A removed unary wrapper consumes a template level but no expression level.
	if (std::find(m_elided_unary.begin(), m_elided_unary.end(), popTarget) != m_elided_unary.end())
		return PcrMapToTarget((*popTarget)[0], pexprTarget, pcrSource, pmodel, before);

	if (EdslopInput == popTarget->Edslop())
	{
		auto input = m_input_col_maps.find(popTarget);
		if (input != m_input_col_maps.end())
		{
			const ULONG id = pcrSource->Id();
			if (auto *column = input->second->Find(&id)) return column;
		}

		// Pdrgpcr enumerates each set in this same order.
		const auto *table = PsymResolve((*popTarget->Pdrgpsym())[0]);
		auto *bound = pmodel->PexprTable(table);
		if (!bound) return nullptr;
		const auto *source = bound->DeriveOutputColumns();
		if (source->Size() == output->Size() && source->FMember(pcrSource))
		{
			CColRefSetIter from(*source), to(*output);
			while (from.Advance() && to.Advance())
				if (from.Pcr() == pcrSource) return to.Pcr();
		}
	}

	for (ULONG ul = 0;
		 ul < popTarget->UlChildren() && ul < pexprTarget->Arity(); ul++)
	{
		CColRef *pcrMapped = PcrMapToTarget(
			(*popTarget)[ul], (*pexprTarget)[ul], pcrSource, pmodel, before);
		// A child can still own columns removed by this node (for example
		// grouping keys omit part of a SetOp row). Do not export those columns
		// to a parent predicate or positional SetOp map.
		if (nullptr != pcrMapped && output->FMember(pcrMapped))
		{
			return pcrMapped;
		}
	}

	// The matcher records children before their parent. A positional step
	// can only descend to earlier sets, even when an arm permutes output IDs.
	const auto *bindings = pmodel->PdrgpexprUnionBindings();
	for (ULONG i = 0; bindings && i < before && i < bindings->Size(); ++i)
	{
		auto *set = CLogicalSetOp::PopConvert((*bindings)[i]->Pop());
		const ULONG pos = set->PdrgpcrOutput()->IndexOf(pcrSource);
		if (gpos::ulong_max == pos) continue;
		const auto *inputs = set->PdrgpdrgpcrInput();
		for (ULONG arm = 0; arm < inputs->Size(); ++arm)
		{
			const auto *columns = (*inputs)[arm];
			if (pos >= columns->Size() || (*columns)[pos] == pcrSource) continue;
			if (auto *mapped = PcrMapToTarget(popTarget, pexprTarget, (*columns)[pos], pmodel, i))
				return mapped;
		}
	}
	return nullptr;
}

CColRefArray *
CDSLInstantiator::PdrgpcrMapToTarget(
	const CDSLOp *popTarget, CExpression *pexprTarget,
	CColRefArray *pdrgpcrSource, const CDSLModel *pmodel) const
{
	if (FColSetContainsArray(pexprTarget->DeriveOutputColumns(), pdrgpcrSource))
	{
		pdrgpcrSource->AddRef();
		return pdrgpcrSource;
	}
	CAutoRef<CColRefArray> mapped(GPOS_NEW(m_mp) CColRefArray(m_mp, pdrgpcrSource->Size()));
	for (ULONG i = 0; i < pdrgpcrSource->Size(); ++i)
	{
		auto *source = (*pdrgpcrSource)[i];
		auto *column = PcrMapToTarget(popTarget, pexprTarget, source, pmodel);
		if (!column || !source->RetrieveType()->MDId()->Equals(column->RetrieveType()->MDId()))
			return nullptr;
		mapped->Append(column);
	}
	return mapped.Reset();
}

CExpression *
CDSLInstantiator::PexprRemapPredicateToChildren(
	const CDSLOp *popLeft, CExpression *pexprLeft,
	const CDSLOp *popRight, CExpression *pexprRight,
	CExpression *pexprSourcePred, const CDSLModel *pmodel,
	const CColRefSet *parameters) const
{
	if (!pexprSourcePred) return nullptr;
	const auto *left = pexprLeft->DeriveOutputColumns();
	const auto *right = pexprRight->DeriveOutputColumns();
	if (parameters && (!parameters->IsDisjoint(left) || !parameters->IsDisjoint(right)))
		return nullptr;
	const auto available = [&](const CColRef *column) {
		return left->FMember(column) || right->FMember(column) ||
			(parameters && parameters->FMember(column));
	};

	CAutoRef<UlongToColRefMap> mapping;
	CColRefSetIter used(*pexprSourcePred->DeriveUsedColumns());
	while (used.Advance())
	{
		CColRef *column = used.Pcr();
		if (available(column)) continue;
		CColRef *lhs = PcrMapToTarget(popLeft, pexprLeft, column, pmodel);
		CColRef *rhs = PcrMapToTarget(popRight, pexprRight, column, pmodel);
		if ((nullptr == lhs) == (nullptr == rhs)) return nullptr;
		if (!mapping.Value()) mapping = GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
		const BOOL inserted GPOS_ASSERTS_ONLY = mapping->Insert(
			GPOS_NEW(m_mp) ULONG(column->Id()), lhs ? lhs : rhs);
		GPOS_ASSERT(inserted);
	}

	// Unchanged predicates were already checked against both inputs above.
	if (!mapping.Value())
	{
		pexprSourcePred->AddRef();
		return pexprSourcePred;
	}
	CAutoRef<CExpression> copy(PexprRemapPredicate(m_mp, pexprSourcePred, mapping.Value()));
	CAutoRef<CExpression> target(PexprRebuildComparisons(m_mp, copy.Value()));
	if (!target.Value()) return nullptr;
	CColRefSetIter remapped(*target->DeriveUsedColumns());
	while (remapped.Advance())
		if (!available(remapped.Pcr())) return nullptr;
	return target.Reset();
}
