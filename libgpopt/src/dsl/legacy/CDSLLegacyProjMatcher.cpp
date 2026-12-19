// Projection views used by untyped rules only.
#include "../match/CDSLProjMatcher.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/operators/CLogicalGbAgg.h"

using namespace gpopt;

namespace
{
// A count-zero compensation Project can hide the requested Apply. Select
// the correlated alternative before the first binding, never after a failure.
CExpression *
PexprLowerProject(CMemoryPool *mp, CExpression *project, EDslOpKind child)
{
	CAutoRef<CExpression> lowered(CDSLMatchView::PexprLowerSubqueries(mp, project, false, false));
	if (EdslopInnerApply != child && EdslopLeftOuterApply != child) return lowered.Reset();
	if (lowered.Value() && COperator::EopLogicalProject == lowered->Pop()->Eopid() &&
		2 == lowered->Arity())
	{
		const auto kind = (*lowered)[0]->Pop()->Eopid();
		if (EdslopInnerApply == child
				? COperator::EopLogicalInnerApply == kind || COperator::EopLogicalInnerCorrelatedApply == kind
				: COperator::EopLogicalLeftOuterApply == kind || COperator::EopLogicalLeftOuterCorrelatedApply == kind)
			return lowered.Reset();
	}
	return CDSLMatchView::PexprLowerSubqueries(mp, project, true, false);
}
}  // namespace

BOOL
CDSLProjMatcher::FMatchLegacyProjection(const CDSLOp *pop, CExpression *project,
	CDSLModel *model) const
{
	const auto &slots = *pop->Pdrgpsym();
	const auto child = (*pop)[0]->Edslop();
	const auto identity = [&](CExpression *input, CColRefArray *columns) {
		return model->FBind(slots[0], columns) && model->FBind(slots[1], columns) &&
			m_pmatcher->FMatch((*pop)[0], input, model);
	};

	const auto kind = project->Pop()->Eopid();
	if (COperator::EopLogicalSelect == kind)
	{
		CExpression *dedup;
		CColRefArray *grouping;
		if (!CDSLMatchView::FDedupIdentity(project, &dedup, &grouping)) return false;
		CAutoRef<CColRefArray> columns(GPOS_NEW(m_mp) CColRefArray(m_mp));
		columns->AppendArray(grouping);
		return identity(dedup, columns.Value());
	}
	if (COperator::EopLogicalLeftSemiJoin == kind && EdslopInSubFilter == child)
	{
		CAutoRef<CColRefArray> columns(project->DeriveOutputColumns()->Pdrgpcr(m_mp));
		if (!columns->Size() || !identity(project, columns.Value())) return false;
		project->AddRef();
		return model->FSetVirtualIdentityProj(slots[1], project);
	}
	if (COperator::EopLogicalProject != kind || 2 != project->Arity()) return false;
	if ((*project)[1]->DeriveHasSubquery())
	{
		CAutoRef<CExpression> lowered(PexprLowerProject(m_mp, project, child));
		return lowered.Value() && m_pmatcher->FMatch(pop, lowered.Value(), model);
	}

	auto *input = (*project)[0];
	if (EdslopInput != child && EdslopProj != child && EdslopAgg != child &&
		COperator::EopLogicalGbAgg == input->Pop()->Eopid())
	{
		// Preserve one unsplit global aggregate. Replaying a local stage as
		// a new logical result breaks the preconditions of native xforms.
		if (2 != input->Arity()) return false;
		const auto *aggregate = CLogicalGbAgg::PopConvert(input->Pop());
		auto *relation = (*input)[0];
		if (COperator::EgbaggtypeGlobal != aggregate->Egbaggtype() ||
			COperator::EopLogicalGbAgg == relation->Pop()->Eopid())
			return false;
		CAutoRef<CColRefSet> required(GPOS_NEW(m_mp) CColRefSet(m_mp));
		if (aggregate->Pdrgpcr()) required->Include(aggregate->Pdrgpcr());
		required->Include((*input)[1]->DeriveUsedColumns());
		required->Intersection(relation->DeriveOutputColumns());
		CAutoRef<CColRefArray> columns(required->Pdrgpcr(m_mp));
		if (!identity(relation, columns.Value())) return false;
		project->AddRef();
		return model->FSetProjAggShell(slots[1], project);
	}

	// Retain the original ORDER/LIMIT chain for target reconstruction.
	CExpression *shell = nullptr;
	if (EdslopLimit != child && EdslopSort != child)
		input = CDSLMatchView::PexprPeelOrderLimit(input, &shell);
	if (!FMatchProjectList(pop, project, input, model)) return false;
	if (!shell) return true;
	shell->AddRef();
	return model->FSetProjLimitShell(slots[1], shell);
}
