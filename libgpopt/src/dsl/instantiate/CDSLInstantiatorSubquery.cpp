// Typed subquery constructors and shared quantified comparisons.
#include "gpopt/dsl/CDSLInstantiator.h"
#include "CDSLInstantiatorUtils.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApplyNotIn.h"
#include "gpopt/operators/CLogicalLeftAntiSemiCorrelatedApplyNotIn.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalLeftSemiCorrelatedApplyIn.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubqueryNotExists.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace gpopt::dslinstantiator
{
// A moved membership may name the other side of an equality. An ambiguous
// source cannot supply an implicit comparison.
const CDSLOp *
PopOnlyBoundInSub(const CDSLOp *root, const CDSLModel *model)
{
	const CDSLOp *found = nullptr;
	const auto visit = [&](const auto &self, const CDSLOp *node) -> BOOL {
		const auto *slots = node->Pdrgpsym();
		if (EdslopInSubFilter == node->Edslop() && slots &&
			(1 == slots->Size() || 5 == slots->Size()) && model->PexprInSubPred((*slots)[0]))
		{
			if (found) return false;
			found = node;
		}
		for (ULONG i = 0; i < node->UlChildren(); ++i)
			if (!self(self, (*node)[i])) return false;
		return true;
	};
	return visit(visit, root) ? found : nullptr;
}

CColRef *
PcrQuantifiedColumn(CExpression *predicate, CExpression *inner)
{
	if (!predicate || COperator::EopScalarCmp != predicate->Pop()->Eopid() ||
		2 != predicate->Arity() || !CUtils::FScalarIdent((*predicate)[1])) return nullptr;
	const auto *column = CScalarIdent::PopConvert((*predicate)[1]->Pop())->Pcr();
	return CDSLMatchView::FQuantifiedScope(inner, column, (*predicate)[0])
		? const_cast<CColRef *>(column) : nullptr;
}

CExpression *
PexprAllApply(CMemoryPool *mp, CExpression *left, CExpression *right,
              CExpression *comparison, CColRef *column, BOOL correlated)
{
	if (correlated)
		return CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApplyNotIn>(
			mp, left, right, column, COperator::EopScalarSubqueryAll, comparison);

	// Only a regular NOT IN Apply stores the violating comparison.
	CAutoRef<CExpression> outer(left), inner(right), predicate(comparison);
	auto *violation = CDSLMatchView::PexprInverseComparison(mp, comparison);
	if (!violation) return nullptr;
	return CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApplyNotIn>(
		mp, outer.Reset(), inner.Reset(), column, COperator::EopScalarSubqueryAll, violation);
}

CExpression *
PexprWithResiduals(CMemoryPool *mp, CExpression *result, const CDSLModel *model)
{
	auto *terms = model->PdrgpexprResidual();
	if (!terms || !terms->Size()) return result;
	// PexprConjunction reads the array and consumes one reference.
	terms->AddRef();
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), result,
		CPredicateUtils::PexprConjunction(mp, terms));
}
}  // namespace gpopt::dslinstantiator

namespace
{
// Reuse the comparison selected by the matcher, including its origin.
BOOL
FValidMembershipJoin(CMemoryPool *mp, CExpression *source, CExpression *outer,
					 CExpression *inner, const CColRefArray *schema)
{
	if (3 != source->Arity()) return false;
	CAutoRef<CColRefArray> left(GPOS_NEW(mp) CColRefArray(mp));
	CAutoRef<CColRefArray> right(GPOS_NEW(mp) CColRefArray(mp));
	return CDSLMatchView::FSplitJoinPredicate((*source)[2], (*source)[0],
			   left.Value(), right.Value(), nullptr) && right->Size() &&
		FColSetContainsArray(outer->DeriveOutputColumns(), left.Value()) &&
		FColSetContainsArray(inner->DeriveOutputColumns(), right.Value()) &&
		(schema ? CColRef::Equals(schema, right.Value())
				: 1 == right->Size() && CDSLMatchView::FSingleValueOutput(inner, (*right)[0])) &&
		outer->DeriveOutputColumns()->IsDisjoint(inner->DeriveOutputColumns()) &&
		!outer->HasOuterRefs() && !inner->HasOuterRefs() &&
		dslproperties::FQueryDemandInsensitive(inner);
}

// Borrow the original scalar head and consume the two rebuilt relations.
CExpression *
PexprQuantifiedSelect(CMemoryPool *mp, CExpression *head, CExpression *outer, CExpression *inner)
{
	head->Pop()->AddRef();
	(*head)[1]->AddRef();
	auto *predicate = GPOS_NEW(mp) CExpression(mp, head->Pop(), inner, (*head)[1]);
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalSelect(mp), outer, predicate);
}

const CDSLOp *
PopSourceQuantifiedForPredicate(const CDSLOp *node, const CDSLSymbol *predicate)
{
	if ((EdslopAny == node->Edslop() || EdslopAll == node->Edslop()) &&
		node->Pdrgpsym() && 2 == node->Pdrgpsym()->Size() &&
		(*node->Pdrgpsym())[0] == predicate)
		return node;
	for (ULONG i = 0; i < node->UlChildren(); ++i)
		if (const auto *found = PopSourceQuantifiedForPredicate((*node)[i], predicate))
			return found;
	return nullptr;
}
}  // namespace

CExpression *
CDSLInstantiator::PexprBuildExists(const CDSLOp *pop, const CDSLModel *model) const
{
	const BOOL negated = EdslopNotExists == pop->Edslop();
	if ((!negated && EdslopExists != pop->Edslop()) || 2 != pop->UlChildren() || !pop->Pdrgpsym())
		return nullptr;
	// The three-slot form can observe projected columns in its join predicate.
	const ULONG count = pop->Pdrgpsym()->Size();
	if (3 == count && !negated) return PexprBuildJoin(pop, model);
	if (count) return nullptr;
	if (!m_prule->FUsesTypedBindings()) return PexprBuildLegacyExists(pop, model);

	// Unnesting and projection removal are separate rewrites.
	CAutoRef<CExpression> outer(PexprBuild((*pop)[0], model));
	if (!outer.Value()) return nullptr;
	CAutoRef<CExpression> inner(PexprBuild((*pop)[1], model));
	if (!inner.Value()) return nullptr;
	COperator *op = negated
		? static_cast<COperator *>(GPOS_NEW(m_mp) CScalarSubqueryNotExists(m_mp))
		: static_cast<COperator *>(GPOS_NEW(m_mp) CScalarSubqueryExists(m_mp));
	return GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp), outer.Reset(),
		GPOS_NEW(m_mp) CExpression(m_mp, op, inner.Reset()));
}

CExpression *
CDSLInstantiator::PexprBuildInSub(const CDSLOp *pop, const CDSLModel *model) const
{
	if (2 != pop->UlChildren() || !pop->Pdrgpsym()) return nullptr;
	const auto &slots = *pop->Pdrgpsym();
	if (1 != slots.Size() && 5 != slots.Size()) return nullptr;
	if (!m_prule->FUsesTypedBindings()) return PexprBuildLegacyInSub(pop, model);
	if (5 == slots.Size()) return PexprBuildJoin(pop, model);

	auto *source = model->PexprInSubCarrier(PsymResolve(slots[0]));
	if (!source) return nullptr;
	CAutoRef<CExpression> outer(PexprBuild((*pop)[0], model));
	if (!outer.Value()) return nullptr;
	CAutoRef<CExpression> inner(PexprBuild((*pop)[1], model));
	if (!inner.Value()) return nullptr;
	const auto *input = (*pop)[1];
	const CColRefArray *schema = nullptr;
	if (EdslopProj == input->Edslop() && !input->FDistinct())
	{
		if (!input->Pdrgpsym() || input->Pdrgpsym()->Size() < 2) return nullptr;
		schema = PdrgpcrResolveCols(PsymResolve((*input->Pdrgpsym())[1]), model);
		if (!schema) return nullptr;
	}

	if (COperator::EopLogicalLeftSemiJoin == source->Pop()->Eopid())
	{
		if (!FValidMembershipJoin(m_mp, source, outer.Value(), inner.Value(), schema)) return nullptr;
		// The comparison already selects the output. Keep real computations.
		if (schema && COperator::EopLogicalProject == inner->Pop()->Eopid() &&
			2 == inner->Arity() && !(*inner)[1]->Arity())
		{
			auto *child = (*inner)[0];
			child->AddRef();
			inner.Reset()->Release();
			inner = child;
		}
		source->Pop()->AddRef();
		(*source)[2]->AddRef();
		return GPOS_NEW(m_mp) CExpression(m_mp, source->Pop(), outer.Reset(), inner.Reset(), (*source)[2]);
	}

	if (!CDSLMatchView::FPlainEqAny(source)) return nullptr;
	const auto *selected = CScalarSubqueryAny::PopConvert(source->Pop())->Pcr();
	if (!selected || !inner->DeriveOutputColumns()->FMember(selected) ||
		(schema ? 1 != schema->Size() || (*schema)[0] != selected
				: !CDSLMatchView::FSingleValueOutput(inner.Value(), selected)) ||
		!outer->DeriveOutputColumns()->ContainsAll((*source)[1]->DeriveUsedColumns()) ||
		!dslproperties::FQueryDemandInsensitive(inner.Value()))
		return nullptr;

	return PexprQuantifiedSelect(m_mp, source, outer.Reset(), inner.Reset());
}

CExpression *
CDSLInstantiator::PexprBuildQuantified(const CDSLOp *pop, const CDSLModel *model) const
{
	if ((EdslopAny != pop->Edslop() && EdslopAll != pop->Edslop()) ||
		2 != pop->UlChildren() || !pop->Pdrgpsym() || 2 != pop->Pdrgpsym()->Size())
		return nullptr;

	const auto *symbol = PsymResolve((*pop->Pdrgpsym())[0]);
	const auto *target = PdrgpcrResolveCols(PsymResolve((*pop->Pdrgpsym())[1]), model);
	if (!target) return nullptr;
	const auto *source = PopSourceQuantifiedForPredicate(m_prule->PfragSrc()->PopRoot(), symbol);
	const auto *owner = source ? (*source->Pdrgpsym())[1] : nullptr;
	CAutoRef<CExpression> predicate;
	if (auto *bound = model->PexprPred(symbol))
	{
		if (!owner) return nullptr;
		predicate = PexprRemapPredicateInputs(m_mp, bound, {{PdrgpcrResolveCols(owner, model), target}});
	}
	else
	{
		const auto *definition = m_prule->Pexprdefs()->Pdef(symbol);
		if (!definition || EdslexprCompare != definition->Edslexpr()) return nullptr;
		predicate = PexprResolvePredicate(symbol, model);
		if (!predicate.Value() || 2 != predicate->Arity()) return nullptr;
		CAutoRef<CColRefSet> declared(GPOS_NEW(m_mp) CColRefSet(m_mp));
		declared->Include(target);
		if (!declared->Equals((*predicate)[0]->DeriveUsedColumns()) ||
			!dslproperties::FQueryDemandInsensitive(predicate.Value()))
			return nullptr;
	}
	if (!predicate.Value()) return nullptr;
	CAutoRef<CExpression> outer(PexprBuild((*pop)[0], model));
	if (!outer.Value()) return nullptr;
	CAutoRef<CExpression> inner(PexprBuild((*pop)[1], model));
	if (!inner.Value()) return nullptr;
	auto *column = PcrQuantifiedColumn(predicate.Value(), inner.Value());
	if (!column) return nullptr;

	auto *carrier = owner ? model->PexprInSubCarrier(owner) : nullptr;
	if (carrier && !CUtils::FApply(carrier->Pop())) return nullptr;
	// Preserve a captured quantifier when rewriting just its subquery. An
	// unchanged projection is an unnesting adapter and must still emit Apply.
	auto *filter = owner && !carrier ? model->PexprFilterCarrier(symbol) : nullptr;
	if (filter && source->Edslop() == pop->Edslop() &&
		COperator::EopLogicalSelect == filter->Pop()->Eopid() &&
		CUtils::FQuantifiedSubquery((*filter)[1]->Pop()) &&
		model->PexprPred(symbol) == predicate.Value())
	{
		auto *head = (*filter)[1];
		if (CScalarSubqueryQuantified::PopConvert(head->Pop())->Pcr() != column)
			return nullptr;
		auto *input = inner.Value();
		if (COperator::EopLogicalProject == input->Pop()->Eopid() &&
			2 == input->Arity() && 0 == (*input)[1]->Arity())
			input = (*input)[0];
		if (!CDSLMatchView::FSameCapturedExpression((*head)[0], input))
		{
			CAutoRef<CExpression> result(PexprQuantifiedSelect(m_mp, head, outer.Reset(), inner.Reset()));
			if (!FValidCapturedScope(model, (*result)[0], (*result)[1])) return nullptr;
			return PexprWithResiduals(m_mp, result.Reset(), model);
		}
	}
	// Only the captured Select can retain a subplan or an enclosing parameter.
	if (predicate->DeriveHasSubquery() ||
		!FColSetContainsArray(outer->DeriveOutputColumns(), target)) return nullptr;
	const BOOL correlated = (carrier && CLogicalApply::PopConvert(carrier->Pop())->FCorrelated()) ||
		inner->HasOuterRefs();
	CExpression *result;
	if (EdslopAny == pop->Edslop())
	{
		result = correlated
			? CUtils::PexprLogicalApply<CLogicalLeftSemiCorrelatedApplyIn>(m_mp,
				outer.Reset(), inner.Reset(), column, COperator::EopScalarSubqueryAny, predicate.Reset())
			: CUtils::PexprLogicalApply<CLogicalLeftSemiApplyIn>(m_mp,
				outer.Reset(), inner.Reset(), column, COperator::EopScalarSubqueryAny, predicate.Reset());
	}
	else
	{
		result = PexprAllApply(m_mp, outer.Reset(), inner.Reset(), predicate.Reset(), column, correlated);
		if (!result) return nullptr;
	}
	return PexprWithResiduals(m_mp, result, model);
}
