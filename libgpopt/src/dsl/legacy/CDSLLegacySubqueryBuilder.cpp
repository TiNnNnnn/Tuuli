// Compatibility builders for untyped EXISTS and membership captures.
#include "gpopt/dsl/CDSLInstantiator.h"
#include "../instantiate/CDSLInstantiatorUtils.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApply.h"
#include "gpopt/operators/CLogicalLeftSemiApply.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CNormalizer.h"
#include "gpopt/operators/CPredicateUtils.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

// Historical membership predicates can refer to the selected column on either side.
static CColRef *
PcrSingleInnerColumn(CExpression *predicate, CExpression *inner)
{
	const auto *outputs = inner->DeriveOutputColumns();
	CColRef *selected = nullptr;
	CColRefSetIter used(*predicate->DeriveUsedColumns());
	while (used.Advance())
	{
		if (!outputs->FMember(used.Pcr())) continue;
		if (selected) return nullptr;
		selected = used.Pcr();
	}
	return selected;
}

CExpression *
CDSLInstantiator::PexprBuildLegacyExists(const CDSLOp *pop, const CDSLModel *model) const
{
	CAutoRef<CExpression> outer(PexprBuild((*pop)[0], model));
	if (!outer.Value()) return nullptr;
	CAutoRef<CExpression> input(PexprBuild((*pop)[1], model));
	if (!input.Value()) return nullptr;

	// Ordinary scalar SELECT values are unobserved by EXISTS. Keep SRFs.
	auto *inner = CDSLExprListUtils::PexprExistentialInput(input.Value());
	auto *outputs = inner->DeriveOutputColumns();
	if (!outputs->Size()) return nullptr;
	auto *column = outputs->PcrFirst();
	const BOOL negated = EdslopNotExists == pop->Edslop();
	inner->AddRef();
	if (!negated && !inner->HasOuterRefs() && inner->DeriveMaxCard().Ull() > 1)
		inner = CUtils::PexprLimit(m_mp, inner, 0, 1);

	auto *apply = negated
		? CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApply>(
			m_mp, outer.Reset(), inner, column, COperator::EopScalarSubqueryNotExists)
		: CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(
			m_mp, outer.Reset(), inner, column, COperator::EopScalarSubqueryExists);
	CAutoRef<CExpression> result(PexprWithResiduals(m_mp, apply, model));
	CAutoRef<CExpression> normalized(CNormalizer::PexprNormalize(m_mp, result.Value()));
	return CNormalizer::PexprPullUpProjections(m_mp, normalized.Value());
}

// A five-slot capture contains the entire predicate. Its separately bound
// residual and all four ordered column vectors must agree after remapping.
BOOL
CDSLInstantiator::FVerifyLegacyInSub(const CDSLOp *pop, const CDSLModel *model,
	CExpression *outer, CExpression *inner, CExpression *predicate) const
{
	const auto &slots = *pop->Pdrgpsym();
	const auto matches = [&](ULONG port, ULONG slot, const CColRefArray *actual) {
		const auto *source = PdrgpcrResolveCols(PsymResolve(slots[slot]), model);
		if (!source) return false;
		CAutoRef<CColRefArray> mapped(PdrgpcrMapToTarget((*pop)[port],
			0 == port ? outer : inner, source, model));
		return mapped.Value() && mapped->Equals(actual);
	};
	CAutoRef<CColRefArray> left(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CColRefArray> right(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CExpressionArray> rest(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	if (!CDSLMatchView::FSplitJoinPredicate(predicate, outer, left.Value(), right.Value(), rest.Value()) ||
		!left->Size() || !rest->Size() || !matches(0, 0, left.Value()) || !matches(1, 1, right.Value()))
		return false;

	CAutoRef<CExpression> expected(PexprRemapPredicateToChildren((*pop)[0], outer, (*pop)[1], inner,
		model->PexprPred(PsymResolve(slots[2])), model));
	if (!expected.Value()) return false;
	CAutoRef<CExpression> residual(CPredicateUtils::PexprConjunction(m_mp, rest.Reset()));
	if (!expected->Matches(residual.Value())) return false;
	CColRefArray *lhs, *rhs;
	const BOOL exact = CDSLColumnDomain::FJoinDependencies(
		m_mp, residual.Value(), outer, inner, &lhs, &rhs);
	CAutoRef<CColRefArray> outerDeps(lhs), innerDeps(rhs);
	return exact && matches(0, 3, lhs) && matches(1, 4, rhs);
}

CExpression *
CDSLInstantiator::PexprBuildLegacyInSub(const CDSLOp *pop, const CDSLModel *model) const
{
	const auto &slots = *pop->Pdrgpsym();
	const BOOL keyed = 5 == slots.Size();
	const auto *target = PsymResolve(slots[0]);
	const auto *owner = target;
	auto *bound = keyed ? model->PexprJoinPred(target, PsymResolve(slots[1])) : nullptr;
	if (!bound) bound = model->PexprInSubPred(owner);
	if (!bound)
	{
		const auto *source = PopOnlyBoundInSub(m_prule->PfragSrc()->PopRoot(), model);
		if (!source) return nullptr;
		owner = (*source->Pdrgpsym())[0];
		bound = model->PexprInSubPred(owner);
	}
	CAutoRef<CExpression> outer(PexprBuild((*pop)[0], model));
	if (!outer.Value()) return nullptr;
	CAutoRef<CExpression> inner(PexprBuild((*pop)[1], model));
	if (!inner.Value()) return nullptr;
	auto *carrier = model->PexprInSubCarrier(owner);
	const BOOL semiJoin = carrier && COperator::EopLogicalLeftSemiJoin == carrier->Pop()->Eopid();
	CAutoRef<CExpression> predicate;
	if (keyed)
	{
		predicate = PexprRemapPredicateToChildren((*pop)[0], outer.Value(), (*pop)[1],
			inner.Value(), bound, model);
		if (!predicate.Value() || !FVerifyLegacyInSub(pop, model, outer.Value(), inner.Value(), predicate.Value()))
			return nullptr;
	}
	else
	{
		const auto *columns = PdrgpcrResolveCols(target, model);
		if (!columns || !FColSetContainsArray(outer->DeriveOutputColumns(), columns)) return nullptr;
		predicate = PexprRemapPredicateInputs(m_mp, bound, {{PdrgpcrResolveCols(owner, model), columns}});
		if (!predicate.Value()) return nullptr;
		auto *selected = PcrSingleInnerColumn(predicate.Value(), inner.Value());
		if (!selected) return nullptr;
		if (!semiJoin)
			return CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(m_mp, outer.Reset(), inner.Reset(),
				selected, COperator::EopScalarSubqueryAny, predicate.Reset());
	}

	const auto origin = semiJoin ? CLogicalLeftSemiJoin::PopConvert(carrier->Pop())->OriginXform()
		: CXform::ExfInvalid;
	return GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CLogicalLeftSemiJoin(m_mp, origin),
		outer.Reset(), inner.Reset(), predicate.Reset());
}
