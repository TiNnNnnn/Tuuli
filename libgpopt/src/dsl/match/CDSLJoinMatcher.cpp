// Complete ON predicates, bare Applies and qualified NOT IN. Key vectors
// and orientation are handled separately in CDSLJoinKeys.cpp.
#include "CDSLJoinMatcher.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoinNotIn.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CPredicateUtils.h"

using namespace gpopt;

namespace
{
// A deferred ON value is local to the join. The Memo group retains the
// original outputs, so require the carrier's entire base row to stay visible.
BOOL
FLocalJoinValue(CExpression *child, const CColRef *column, CExpression *predicate)
{
	if (COperator::EopLogicalLeftOuterCorrelatedApply != child->Pop()->Eopid() ||
		3 != child->Arity() || !CUtils::FScalarConstTrue((*child)[2]))
		return false;
	const auto *apply = CLogicalApply::PopConvert(child->Pop());
	const auto *inner = apply->PdrgPcrInner();
	return COperator::EopScalarSubquery == apply->EopidOriginSubq() &&
		   nullptr != inner && 1 == inner->Size() && (*inner)[0] == column &&
		   !(*child)[0]->DeriveOutputColumns()->FMember(column) &&
		   predicate->DeriveUsedColumns()->FMember(column) &&
		   dslproperties::FDeferredColumnsProvablySafe(child, predicate->DeriveUsedColumns(), true);
}

BOOL
FJoinOperator(const CDSLOp *pattern, COperator::EOperatorId id)
{
	if (EdslopExists == pattern->Edslop()) return COperator::EopLogicalLeftSemiJoin == id;
	if (pattern->Eopid() == id) return true;
	switch (pattern->Edslop())
	{
		case EdslopSemiApply:
			return COperator::EopLogicalLeftSemiCorrelatedApply == id ||
				   COperator::EopLogicalLeftSemiApplyIn == id ||
				   COperator::EopLogicalLeftSemiCorrelatedApplyIn == id;
		case EdslopAntiApply:
			return COperator::EopLogicalLeftAntiSemiCorrelatedApply == id;
		case EdslopInnerApply:
			return COperator::EopLogicalInnerCorrelatedApply == id;
		case EdslopLeftOuterApply:
			return COperator::EopLogicalLeftOuterCorrelatedApply == id;
		case EdslopAntiApplyNotIn:
			return COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn == id;
		default:
			return false;
	}
}

// A zero-slot Apply has no place to capture a predicate or hidden columns.
BOOL
FBareApply(CMemoryPool *mp, const CDSLOp *pattern, CExpression *join)
{
	const auto kind = pattern->Edslop();
	const BOOL outer = EdslopLeftOuterApply == kind;
	const auto id = join->Pop()->Eopid();
	const BOOL scalar = outer && COperator::EopLogicalLeftOuterCorrelatedApply == id;
	if ((!scalar && id != pattern->Eopid()) || !CUtils::FScalarConstTrue((*join)[2]))
		return false;

	auto *apply = CLogicalApply::PopConvert(join->Pop());
	auto *inner = apply->PdrgPcrInner();
	const auto origin = apply->EopidOriginSubq();
	if (apply->FCorrelated() != scalar) return false;
	if (EdslopSemiApply == kind || EdslopAntiApply == kind)
	{
		if (!inner || !inner->Size()) return COperator::EopSentinel == origin;
		return 1 == inner->Size() && (*join)[1]->DeriveOutputColumns()->FMember((*inner)[0]) &&
			origin == (EdslopSemiApply == kind ? COperator::EopScalarSubqueryExists
											   : COperator::EopScalarSubqueryNotExists);
	}

	if (origin != (scalar ? COperator::EopScalarSubquery : COperator::EopSentinel) ||
		!inner || 0 == inner->Size() ||
		(scalar ? 1 != inner->Size() : 0 != (*join)[1]->DeriveOuterReferences()->Size()) ||
		(outer && 1 < (*join)[1]->DeriveMaxCard().Ull()))
		return false;

	CAutoRef<CColRefSet> columns(GPOS_NEW(mp) CColRefSet(mp));
	columns->Include(inner);
	return columns->Size() == inner->Size() && columns->Equals((*join)[1]->DeriveOutputColumns());
}

// Keep the exact dependency vectors alive until both children have matched.
struct SJoinPredicate
{
	CExpression *predicate;
	CColRefArray *left, *right;
	BOOL exact;

	SJoinPredicate(CMemoryPool *mp, CExpression *join, CExpression *pred)
		: predicate(pred), exact(CDSLColumnDomain::FJoinDependencies(
			  mp, pred, (*join)[0], (*join)[1], &left, &right))
	{
	}
	SJoinPredicate(const SJoinPredicate &) = delete;
	~SJoinPredicate()
	{
		left->Release();
		right->Release();
	}

	BOOL FBind(const CDSLMatcher *matcher, CDSLModel *model,
			   const CDSLSymbolArray &symbols, ULONG offset) const
	{
		return matcher->FMatchPredicate(symbols[offset], predicate, model) &&
			model->FBind(symbols[offset + 1], left) && model->FBind(symbols[offset + 2], right);
	}
};
}  // namespace

BOOL
CDSLJoinMatcher::FMatch(const CDSLOp *popJoin, CExpression *pexprJoin, CDSLModel *pmodel) const
{
	GPOS_ASSERT(popJoin && pexprJoin);
	const auto kind = popJoin->Edslop();
	const auto eopid = pexprJoin->Pop()->Eopid();
	const auto *symbols = popJoin->Pdrgpsym();
	if (!symbols || 2 != popJoin->UlChildren()) return false;
	const ULONG count = symbols->Size();
	if (!CDSLOpKindTable::FValidSymbolCount(kind, count) ||
		((EdslopFullJoin == kind || EdslopExists == kind) && 3 != count))
		return false;

	const BOOL bindings = m_prule && m_prule->FUsesTypedBindings();
	if (!bindings && EdslopInnerApply == kind && 4 == count &&
		COperator::EopLogicalSelect == eopid && 2 == pexprJoin->Arity())
	{
		CAutoRef<CExpression> view(CDSLMatchView::PexprLowerSubqueries(m_mp, pexprJoin));
		return view.Value() && FJoinOperator(popJoin, view->Pop()->Eopid()) &&
			FMatch(popJoin, view.Value(), pmodel);
	}
	if (3 != pexprJoin->Arity() || !FJoinOperator(popJoin, eopid)) return false;
	if (0 == count)
		return FBareApply(m_mp, popJoin, pexprJoin) &&
			m_pmatcher->FMatch((*popJoin)[0], (*pexprJoin)[0], pmodel) &&
			m_pmatcher->FMatch((*popJoin)[1], (*pexprJoin)[1], pmodel);

	if (bindings && !CDSLExprListUtils::FRowScalar((*pexprJoin)[2])) return false;
	// A structural source needs the literal ON predicate. IN may hide it in
	// the inner relation, even though target-only bindings can use the view.
	if (bindings && m_prule->Pexprdefs()->FHasMatchBindings() && EdslopSemiApply == kind &&
		(COperator::EopLogicalLeftSemiApplyIn == eopid ||
		 COperator::EopLogicalLeftSemiCorrelatedApplyIn == eopid))
		return false;
	if (EdslopInnerApply == kind || EdslopLeftOuterApply == kind)
	{
		CLogicalApply *apply = CLogicalApply::PopConvert(pexprJoin->Pop());
		if (apply->FCorrelated() && COperator::EopScalarSubquery != apply->EopidOriginSubq())
			return false;
		if (apply->FCorrelated() && dslproperties::FScalarSubplanMayReturnMany(m_mp, (*pexprJoin)[1]))
		{
			// Only a local rewrite can keep this native cardinality check.
			// The builder verifies both children, the selected columns and the predicate.
			const CDSLOp *target = m_prule ? m_prule->PfragTgt()->PopRoot() : nullptr;
			if (!bindings || popJoin != m_prule->PfragSrc()->PopRoot() ||
				target->Edslop() != popJoin->Edslop() || !target->Pdrgpsym() ||
				target->Pdrgpsym()->Size() != 4 ||
				(*popJoin)[0]->Edslop() != EdslopInput || (*popJoin)[1]->Edslop() != EdslopInput)
				return false;
		}
	}
	// ALL continues after UNKNOWN; the DSL NULL-aware carrier may stop there.
	// As for scalar quantified captures, both RHS and comparison must be safe.
	if (EdslopAntiApplyNotIn == kind &&
		(!dslproperties::FQueryDemandInsensitive((*pexprJoin)[1]) ||
		 !dslproperties::FQueryDemandInsensitive((*pexprJoin)[2])))
	{
		return false;
	}
	if (EdslopSemiApply == kind && COperator::EopLogicalLeftSemiApplyIn == eopid &&
		CUtils::FScalarConstTrue((*pexprJoin)[2]))
	{
		CAutoRef<CExpression> view(CDSLMatchView::PexprApplyInPredicate(m_mp, pexprJoin));
		if (view.Value()) return FMatch(popJoin, view.Value(), pmodel);
	}

	// An inner-join alternative in a semi-join Memo group exposes only its preserved side.
	// Bind a two-sided DSL relation only when its observable row is available above the join.
	if (EdslopInnerJoin == kind && pexprJoin->Pgexpr())
	{
		const auto *outputs = pexprJoin->DeriveOutputColumns();
		for (ULONG side = 0; side < 2; ++side)
		{
			CColRefSetIter cols(*(*pexprJoin)[side]->DeriveOutputColumns());
			while (cols.Advance())
				if (CDSLColumnDomain::FObservable(cols.Pcr()) && !outputs->FMember(cols.Pcr()) &&
					!(bindings && 3 == count &&
					  FLocalJoinValue((*pexprJoin)[side], cols.Pcr(), (*pexprJoin)[2])))
					return false;
		}
	}

	if (EdslopAntiJoinNotIn == kind && 6 == count)
		return FMatchQualifiedNotIn(popJoin, pexprJoin, pmodel);
	if (3 == count || CDSLOpKindTable::FApply(kind))
		return FMatchOn(popJoin, pexprJoin, pmodel);
	return FMatchKeys(popJoin, pexprJoin, pmodel);
}

BOOL
CDSLJoinMatcher::FMatchOn(const CDSLOp *pattern, CExpression *join, CDSLModel *model) const
{
	const auto kind = pattern->Edslop();
	const auto &symbols = *pattern->Pdrgpsym();
	CExpression *predicate = (*join)[2];
	CAutoRef<CExpression> inverse;
	// Correlated NOT IN already exposes the user comparison.
	if (EdslopAntiJoinNotIn == kind || (EdslopAntiApplyNotIn == kind &&
		COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn != join->Pop()->Eopid()))
	{
		inverse = CDSLMatchView::PexprInverseComparison(m_mp, predicate);
		predicate = inverse.Value();
		if (!predicate) return false;
	}

	SJoinPredicate on(m_mp, join, predicate);
	if (!on.exact || !m_pmatcher->FMatch((*pattern)[0], (*join)[0], model) ||
		!m_pmatcher->FMatch((*pattern)[1], (*join)[1], model) ||
		!on.FBind(m_pmatcher, model, symbols, 0))
		return false;
	if (!CDSLOpKindTable::FApply(kind)) return true;

	CAutoRef<CColRefArray> correlations(GPOS_NEW(m_mp) CColRefArray(m_mp));
	const auto *outer = (*join)[0]->DeriveOutputColumns();
	CColRefSetIter refs(*(*join)[1]->DeriveOuterReferences());
	while (refs.Advance())
		if (outer->FMember(refs.Pcr())) correlations->Append(refs.Pcr());
	if (!model->FBind(symbols[3], correlations.Value())) return false;

	// Preserve native inner-column and origin metadata for target construction.
	if (EdslopInnerApply == kind || EdslopLeftOuterApply == kind ||
		((EdslopSemiApply == kind || EdslopAntiApply == kind) &&
		 m_prule && m_prule->FUsesTypedBindings()))
	{
		join->AddRef();
		return model->FSetApplyCarrier(symbols[0], join);
	}
	return true;
}

BOOL
CDSLJoinMatcher::FMatchQualifiedNotIn(const CDSLOp *pattern, CExpression *join,
									 CDSLModel *model) const
{
	// Memo can reorder conjunctions. The operator identifies the comparison,
	// and the remaining conjunct must be a guarded qualifier or literal TRUE.
	auto *raw = CLogicalLeftAntiSemiJoinNotIn::PopConvert(join->Pop())->PexprNotInComparison();
	if (!raw) return false;
	CAutoRef<CExpressionArray> parts(CPredicateUtils::PdrgpexprConjuncts(m_mp, (*join)[2]));
	CAutoRef<CExpressionArray> rest(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	BOOL found = false;
	for (ULONG i = 0; i < parts->Size(); ++i)
	{
		auto *part = (*parts)[i];
		if (!found && CUtils::Equals(raw, part))
		{
			found = true;
			continue;
		}
		part->AddRef();
		rest->Append(part);
	}
	if (!found) return false;
	CAutoRef<CExpression> comparison(CDSLMatchView::PexprInverseComparison(m_mp, raw));
	if (!comparison.Value()) return false;
	CAutoRef<CExpression> guard(CPredicateUtils::PexprConjunction(m_mp, rest.Reset()));
	auto *qualifier = guard.Value();
	if (COperator::EopScalarBooleanTest == qualifier->Pop()->Eopid() &&
		CScalarBooleanTest::EbtIsTrue == CScalarBooleanTest::PopConvert(qualifier->Pop())->Ebt())
		qualifier = (*qualifier)[0];
	else if (!CUtils::FScalarConstTrue(qualifier))
		return false;

	SJoinPredicate test(m_mp, join, comparison.Value()), filter(m_mp, join, qualifier);
	return test.exact && filter.exact &&
		m_pmatcher->FMatch((*pattern)[0], (*join)[0], model) &&
		m_pmatcher->FMatch((*pattern)[1], (*join)[1], model) &&
		test.FBind(m_pmatcher, model, *pattern->Pdrgpsym(), 0) &&
		filter.FBind(m_pmatcher, model, *pattern->Pdrgpsym(), 3);
}
