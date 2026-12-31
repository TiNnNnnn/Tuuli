// Build target joins from complete predicates or ordered equality keys.
#include "gpopt/dsl/CDSLInstantiator.h"
#include "CDSLInstantiatorUtils.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalFullOuterJoin.h"
#include "gpopt/operators/CLogicalInnerJoin.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoin.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoinNotIn.h"
#include "gpopt/operators/CLogicalLeftOuterJoin.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{
// The marker preserves the raw comparison when the Memo reorders AND children.
COperator *
PopJoin(CMemoryPool *mp, EDslOpKind kind, CExpression *membership, CExpression *marker)
{
	switch (kind)
	{
		case EdslopInnerJoin:
			return GPOS_NEW(mp) CLogicalInnerJoin(mp);
		case EdslopLeftJoin:
			return GPOS_NEW(mp) CLogicalLeftOuterJoin(mp);
		case EdslopFullJoin:
			return GPOS_NEW(mp) CLogicalFullOuterJoin(mp);
		case EdslopSemiJoin:
		case EdslopExists:
			return GPOS_NEW(mp) CLogicalLeftSemiJoin(mp);
		case EdslopInSubFilter:
		{
			const auto origin = membership &&
				COperator::EopLogicalLeftSemiJoin == membership->Pop()->Eopid()
				? CLogicalLeftSemiJoin::PopConvert(membership->Pop())->OriginXform()
				: CXform::ExfInvalid;
			return GPOS_NEW(mp) CLogicalLeftSemiJoin(mp, origin);
		}
		case EdslopAntiJoin:
			return GPOS_NEW(mp) CLogicalLeftAntiSemiJoin(mp);
		case EdslopAntiJoinNotIn:
			if (!marker) return GPOS_NEW(mp) CLogicalLeftAntiSemiJoinNotIn(mp);
			marker->AddRef();
			return GPOS_NEW(mp) CLogicalLeftAntiSemiJoinNotIn(mp, marker);
		default:
			return nullptr;
	}
}

BOOL
FIndependentInputs(CExpression *left, CExpression *right, EDslOpKind kind)
{
	// Keyed membership admits no outer references. Ordinary joins can refer
	// to an enclosing scope, but never to the opposite input.
	const auto *lhs = left->DeriveOuterReferences();
	const auto *rhs = right->DeriveOuterReferences();
	if (EdslopInSubFilter == kind) return !lhs->Size() && !rhs->Size();
	return lhs->IsDisjoint(right->DeriveOutputColumns()) &&
		rhs->IsDisjoint(left->DeriveOutputColumns());
}
}  // namespace

CExpression *
CDSLInstantiator::PexprJoinKeys(const CDSLOp *pop, const CDSLModel *model) const
{
	const auto &symbols = *pop->Pdrgpsym();
	const auto *lhs = PsymResolve(symbols[0]);
	const auto *rhs = PsymResolve(symbols[1]);
	const BOOL residual = 5 == symbols.Size() || 7 == symbols.Size();
	CExpression *predicate = model->PexprJoinPred(lhs, rhs, residual);
	if (!predicate)
	{
		if (const auto *source = PopOnlyBoundInSub(m_prule->PfragSrc()->PopRoot(), model))
		{
			const auto &slots = *source->Pdrgpsym();
			if ((1 == slots.Size() || (!residual && 5 == slots.Size())) &&
				(lhs == slots[0] || rhs == slots[0]))
				predicate = model->PexprInSubPred(slots[0]);
		}
	}
	if (predicate)
	{
		predicate->AddRef();
		return predicate;
	}

	// No Join or IN capture: the two ordered key vectors specify equality.
	if (!lhs || !rhs) return nullptr;
	const auto *left = PdrgpcrResolveCols(lhs, model);
	const auto *right = PdrgpcrResolveCols(rhs, model);
	if (!left || !right || !left->Size() || left->Size() != right->Size()) return nullptr;
	CAutoRef<CExpressionArray> terms(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	for (ULONG i = 0; i < left->Size(); ++i)
		terms->Append(CUtils::PexprScalarEqCmp(m_mp, (*left)[i], (*right)[i]));
	return CPredicateUtils::PexprConjunction(m_mp, terms.Reset());
}

// After remapping, an exact union still does not guarantee the correct
// partition. Check each declaration against its own rebuilt child.
BOOL
CDSLInstantiator::FJoinScopes(const CDSLOp *pop, const CDSLModel *model, CExpression *left,
							   CExpression *right, CExpression *predicate, ULONG offset) const
{
	CColRefArray *actual[2];
	const BOOL exact = CDSLColumnDomain::FJoinDependencies(
		m_mp, predicate, left, right, &actual[0], &actual[1]);
	CAutoRef<CColRefArray> lhs(actual[0]), rhs(actual[1]);
	if (!exact) return false;
	CExpression *children[] = {left, right};
	for (ULONG i = 0; i < 2; ++i)
	{
		auto *declared = PdrgpcrResolveCols((*pop->Pdrgpsym())[offset + i + 1], model);
		if (!declared) return false;
		CAutoRef<CColRefArray> mapped(PdrgpcrMapToTarget((*pop)[i], children[i], declared, model));
		if (!mapped.Value()) return false;
		if (mapped->Equals(actual[i])) continue;
		CAutoRef<CColRefSet> expected(GPOS_NEW(m_mp) CColRefSet(m_mp));
		expected->Include(mapped.Value());
		if (expected->Size() != actual[i]->Size() || !FColSetContainsArray(expected.Value(), actual[i]))
			return false;
	}
	return true;
}

CExpression *
CDSLInstantiator::PexprBuildJoin(const CDSLOp *pop, const CDSLModel *model) const
{
	if (2 != pop->UlChildren() || !pop->Pdrgpsym()) return nullptr;
	const auto kind = pop->Edslop();
	const auto &symbols = *pop->Pdrgpsym();
	const ULONG count = symbols.Size();
	if (!CDSLOpKindTable::FJoinLayout(kind, count)) return nullptr;
	const BOOL apply = CDSLOpKindTable::FApply(kind);
	const BOOL qualified = EdslopAntiJoinNotIn == kind && 6 == count;
	const BOOL residual = 5 == count || 7 == count;
	const BOOL completeOn = count && (3 == count || qualified || apply);
	const BOOL typed = m_prule->FUsesTypedBindings();

	// Resolve each scalar only once. Before building children, its declared
	// dependencies must cover exactly the columns that it reads.
	struct SScope
	{
		const CColRefArray *lhs = nullptr;
		const CColRefArray *rhs = nullptr;
	};
	SScope onScope, extraScope;
	const auto resolve = [&](ULONG offset, SScope &scope) -> CExpression * {
		CAutoRef<CExpression> pred(PexprResolvePredicate(symbols[offset], model));
		scope.lhs = PdrgpcrResolveCols(symbols[offset + 1], model);
		scope.rhs = PdrgpcrResolveCols(symbols[offset + 2], model);
		if (!pred.Value() || !scope.lhs || !scope.rhs) return nullptr;
		return FExactDependencies(m_mp, pred->DeriveUsedColumns(), scope.lhs, scope.rhs)
			? pred.Reset() : nullptr;
	};
	const ULONG extraOffset = qualified ? 3 : (5 == count ? 2 : 4);
	CAutoRef<CExpression> source, extra;
	if (completeOn)
	{
		source = resolve(0, onScope);
		if (!source.Value()) return nullptr;
	}
	if (residual || qualified)
	{
		extra = resolve(extraOffset, extraScope);
		if (!extra.Value()) return nullptr;
	}
	if (count && !completeOn)
	{
		source = PexprJoinKeys(pop, model);
		if (!source.Value()) return nullptr;
	}

	const auto buildInput = [&](const CDSLOp *input) {
		if (typed && completeOn && !apply && EdslopProj == input->Edslop())
			return PexprBuildProj(input, model, true /*joinInput*/);
		return PexprBuild(input, model);
	};
	CAutoRef<CExpression> left(buildInput((*pop)[0]));
	if (!left.Value()) return nullptr;
	CAutoRef<CExpression> right(buildInput((*pop)[1]));
	if (!right.Value()) return nullptr;
	if (!count && (EdslopSemiApply == kind || EdslopAntiApply == kind))
		return PexprBuildApply(pop, model, left.Reset(), right.Reset(), nullptr);
	const BOOL overlap = !left->DeriveOutputColumns()->IsDisjoint(right->DeriveOutputColumns());
	if (overlap || (!apply && !FIndependentInputs(left.Value(), right.Value(), kind)))
	{
		if (GPOS_FTRACE(EopttracePrintDSLRule))
			GPOS_TRACE_FORMAT("DSL_INSTANTIATE_TRACE operator=%s status=rejected reason=%s",
				CDSLOpKindTable::SzName(kind),
				overlap ? "overlapping_child_outputs" : "dependent_join_inputs");
		return nullptr;
	}
	// A join can project a deferred SubPlan before its parent CASE demands it.
	const auto safeToProject = [](CExpression *input) {
		return dslproperties::FDeferredColumnsProvablySafe(
			input, input->DeriveOutputColumns(), true /*deterministic*/, true /*allowQuantified*/);
	};
	if (!apply && (!safeToProject(left.Value()) || !safeToProject(right.Value()))) return nullptr;
	if (!count) return PexprBuildApply(pop, model, left.Reset(), right.Reset(), nullptr);

	const auto remap = [&](CAutoRef<CExpression> &value, const SScope &scope,
						   ULONG offset, BOOL check) -> CExpression * {
		// resolve checked the union. With disjoint children, containment on each
		// side proves the exact partition and leaves every column unchanged.
		if (check && FColSetContainsArray(left->DeriveOutputColumns(), scope.lhs) &&
			FColSetContainsArray(right->DeriveOutputColumns(), scope.rhs))
		{
			GPOS_ASSERT(FJoinScopes(pop, model, left.Value(), right.Value(), value.Value(), offset));
			return value.Reset();
		}
		CAutoRef<CExpression> mapped(PexprRemapPredicateToChildren(
			(*pop)[0], left.Value(), (*pop)[1], right.Value(), value.Value(), model));
		if (!mapped.Value() || (check &&
			!FJoinScopes(pop, model, left.Value(), right.Value(), mapped.Value(), offset)))
			return nullptr;
		return mapped.Reset();
	};
	CAutoRef<CExpression> base(remap(source, onScope, 0, typed && completeOn));
	if (!base.Value()) return nullptr;

	const BOOL negate = EdslopAntiJoinNotIn == kind;
	CAutoRef<CExpression> predicate(negate ?
		CDSLMatchView::PexprInverseComparison(m_mp, base.Value()) : base.Reset());
	if (!predicate.Value()) return nullptr;
	CAutoRef<CExpression> comparison;
	if (extra.Value())
	{
		CAutoRef<CExpression> filter(remap(extra, extraScope, extraOffset, typed || residual));
		if (!filter.Value()) return nullptr;
		if (qualified)
		{
			// The RHS filter accepts only TRUE. NOT IN itself also observes UNKNOWN.
			predicate->AddRef();
			comparison = predicate.Value();
			filter = GPOS_NEW(m_mp) CExpression(m_mp,
				GPOS_NEW(m_mp) CScalarBooleanTest(m_mp, CScalarBooleanTest::EbtIsTrue), filter.Reset());
		}
		CAutoRef<CExpression> first(predicate.Reset());
		predicate = CPredicateUtils::PexprConjunction(m_mp, first.Value(), filter.Value());
	}
	if (typed && !CDSLExprListUtils::FRowScalar(predicate.Value())) return nullptr;
	if (apply)
		return PexprBuildApply(pop, model, left.Reset(), right.Reset(), predicate.Reset());

	CExpression *membership = EdslopInSubFilter == kind
		? model->PexprInSubCarrier(PsymResolve(symbols[0])) : nullptr;
	COperator *op = PopJoin(m_mp, kind, membership, comparison.Value());
	if (!op) return nullptr;
	CAutoRef<CExpression> result(GPOS_NEW(m_mp)
		CExpression(m_mp, op, left.Reset(), right.Reset(), predicate.Reset()));
	if (4 == count || 7 == count)
	{
		const auto *output = PdrgpcrResolveCols(PsymResolve(symbols[2]), model);
		const auto *schema = PdrgpcrResolveCols(PsymResolve(symbols[3]), model);
		if (!output || !schema || !output->Equals(schema)) return nullptr;
		const auto *actual = result->DeriveOutputColumns();
		if (output->Size() != actual->Size()) return nullptr;
		CColRefSetIter columns(*actual);
		ULONG i = 0;
		while (columns.Advance())
			if (columns.Pcr() != (*output)[i++]) return nullptr;
	}
	return result.Reset();
}
