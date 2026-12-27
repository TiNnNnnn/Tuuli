#include "gpopt/dsl/CDSLMatcher.h"

#include "CDSLFilterCarrier.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"

using namespace gpopt;

BOOL
CDSLMatcher::FMatchFilter(const CDSLOp *pop, CExpression *pexpr, CDSLModel *pmodel) const
{
	const BOOL typed = nullptr != m_prule && m_prule->FUsesTypedBindings();
	const BOOL source_pattern = typed && m_prule->Pexprdefs()->FHasMatchBindings();
	// Target-only rules can encounter a preprocessed join or semi-apply carrier.
	if (!typed || (!source_pattern && COperator::EopLogicalSelect != pexpr->Pop()->Eopid()))
		return dslfilter::CDSLFilterCarrier(m_mp, this).FMatch(pop, pexpr, pmodel);
	if (source_pattern &&
		COperator::EopLogicalInnerJoin == pexpr->Pop()->Eopid())
	{
		CExpression *view = CDSLMatchView::PexprCorrelatedInnerJoinFilter(
			m_mp, pexpr, true /*complete predicate*/);
		if (nullptr == view) return false;
		const BOOL matched = FMatch(pop, view, pmodel);
		view->Release();
		return matched;
	}
	CDSLSymbolArray *symbols = pop->Pdrgpsym();
	if (COperator::EopLogicalSelect != pexpr->Pop()->Eopid() ||
		2 != pexpr->Arity() ||
		(2 != symbols->Size() && 3 != symbols->Size()) ||
		!CDSLExprListUtils::FRowScalar((*pexpr)[1]) ||
		(2 == symbols->Size() &&
		 !(*pexpr)[0]->DeriveOutputColumns()->ContainsAll(
			 (*pexpr)[1]->DeriveUsedColumns())))
	{
		return false;
	}
	for (ULONG i = 1; i < symbols->Size(); i++)
	{
		CColRefArray *columns = CDSLColumnDomain::PdrgpcrFilterDependencies(
			m_mp, pop, (*pexpr)[1], (*pexpr)[0], i);
		const BOOL bound = pmodel->FBind((*symbols)[i], columns);
		columns->Release();
		if (!bound)
			return false;
	}
	// ANY/ALL store the inner output on the operator, outside DeriveUsedColumns().
	const COperator::EOperatorId quantified[] = {
		COperator::EopScalarSubqueryAny, COperator::EopScalarSubqueryAll};
	if ((*pexpr)[1]->DeriveHasSubquery() &&
		CUtils::FHasOp((*pexpr)[1], quantified, GPOS_ARRAY_SIZE(quantified)))
	{
		pexpr->AddRef();
		if (!pmodel->FSetFilterCarrier((*symbols)[0], pexpr)) return false;
	}
	if (pop == m_inputFirstFilter)
	{
		// A predicate occurrence may share its column with the input pattern.
		return FMatch((*pop)[0], (*pexpr)[0], pmodel) &&
			FMatchPredicate((*symbols)[0], (*pexpr)[1], pmodel);
	}
	if (!FMatchPredicate((*symbols)[0], (*pexpr)[1], pmodel))
		return false;
	if (FMatch((*pop)[0], (*pexpr)[0], pmodel))
		return true;
	if (nullptr == m_failedContextFilter && EdslopInput != (*pop)[0]->Edslop() &&
		nullptr != pmodel->PcontextScalar((*symbols)[0]))
		m_failedContextFilter = pop;
	return false;
}
