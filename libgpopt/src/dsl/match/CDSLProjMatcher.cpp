//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLProjMatcher.cpp
//
//	@doc:
//		Implementation of the Proj symbol binder (see CDSLProjMatcher.h). Migrates
//		the SEMANTICS of WeTune's Proj match: bind the projected-column symbols,
//		recurse the relational child.
//---------------------------------------------------------------------------
#include "CDSLProjMatcher.h"

#include "gpos/base.h"
#include "gpos/common/CAutoRef.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CColRefSetIter.h"
#include "CDSLAggMatcher.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/search/CGroupExpression.h"

using namespace gpopt;

namespace
{
// A ProjectSet exposes named output columns. Keep each SRF in its original
// zip position. Only repeatable, error-free scalar items may cross a call.
CExpression *
PexprSetCallsFirst(CMemoryPool *mp, CExpression *project)
{
	CExpression *list = (*project)[1];
	if (!list->DeriveHasNonScalarFunction() || !CDSLExprListUtils::FTypedProjectList(list) ||
		(list->Pgexpr() && list->Arity() != list->Pgexpr()->Arity()))
		return nullptr;
	BOOL computed = false, interleaved = false;
	for (ULONG i = 0; i < list->Arity(); ++i)
	{
		CExpression *value = (*(*list)[i])[0];
		if (value->DeriveHasNonScalarFunction())
			interleaved |= computed;
		else if (value->Pop()->Eopid() != COperator::EopScalarIdent &&
				 value->Pop()->Eopid() != COperator::EopScalarConst)
			computed = true;
	}
	if (!interleaved) return nullptr;
	for (ULONG i = 0; i < list->Arity(); ++i)
	{
		CExpression *value = (*(*list)[i])[0];
		if (!value->DeriveHasNonScalarFunction() &&
			(!CDSLExprListUtils::FRowScalar(value) || !dslproperties::FQueryDemandInsensitive(value)))
			return nullptr;
	}

	CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
	for (BOOL wantSet : {true, false})
		for (ULONG i = 0; i < list->Arity(); ++i)
		{
			CExpression *item = (*list)[i];
			if (item->DeriveHasNonScalarFunction() != wantSet) continue;
			item->AddRef();
			items->Append(item);
		}
	(*project)[0]->AddRef();
	project->Pop()->AddRef();
	return GPOS_NEW(mp) CExpression(mp, project->Pop(), (*project)[0],
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items));
}
}  // namespace

//---------------------------------------------------------------------------
//	@function:
//		CDSLProjMatcher::FMatchCompute
//---------------------------------------------------------------------------
BOOL
CDSLProjMatcher::FMatchCompute(const CDSLOp *popCompute,
							   CExpression *pexprProject,
							   CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != popCompute);
	const BOOL expands = EdslopProjectSet == popCompute->Edslop();
	GPOS_ASSERT(expands || EdslopCompute == popCompute->Edslop());
	GPOS_ASSERT(nullptr != pexprProject);

	if (COperator::EopLogicalProject != pexprProject->Pop()->Eopid() ||
		2 != pexprProject->Arity() || 1 != popCompute->UlChildren() ||
		nullptr == popCompute->Pdrgpsym() ||
		3 != popCompute->Pdrgpsym()->Size() ||
		COperator::EopScalarProjectList != (*pexprProject)[1]->Pop()->Eopid())
	{
		return false;
	}

	CDSLSymbolArray *pdrgpsym = popCompute->Pdrgpsym();
	CExpression *pexprList = (*pexprProject)[1];
	const BOOL exact = nullptr != m_pmatcher->Prule() &&
		m_pmatcher->Prule()->FUsesTypedBindings();
	// Fresh outputs and no sibling dependencies. Outer references are allowed,
	// but construction must retain their original scope. SRFs are not Compute.
	const auto *split = expands && exact
		? m_pmatcher->Prule()->Pexprdefs()->Pdef((*pdrgpsym)[0]) : nullptr;
	const BOOL splitSet = split && split->Binding() == CDSLExpressionDefinitions::EMatch &&
		split->Edslexpr() == EdslexprConcat;
	CAutoRef<CExpression> setView;
	if (splitSet)
	{
		setView = PexprSetCallsFirst(m_mp, pexprProject);
		if (setView.Value())
		{
			pexprProject = setView.Value();
			pexprList = (*pexprProject)[1];
		}
	}
	CExpression *input = (*pexprProject)[0];
	if (expands ? (splitSet ? !pexprList->DeriveHasNonScalarFunction()
							: !CDSLExprListUtils::FSetProjectList(pexprList, input))
				: exact && !CDSLExprListUtils::FComputeList(pexprList, input))
		return false;
	// Bind the input before selecting a list decomposition. Its dependency
	// guards may distinguish structurally identical expressions.
	const BOOL fBound = FBindProjectColumns(pexprList, (*pdrgpsym)[1], (*pdrgpsym)[2], pmodel) &&
		m_pmatcher->FMatch((*popCompute)[0], input, pmodel) &&
		m_pmatcher->FMatchExpression((*pdrgpsym)[0], pexprList, pmodel);
	if (fBound && splitSet && !CDSLExprListUtils::FSetProjectList(
			pexprList, input, pmodel->PexprExpr(split->PsymOperand(1))))
		return false;
	if (fBound && exact)
	{
		pexprProject->AddRef();
		if (!pmodel->FSetProjectListCarrier((*pdrgpsym)[0], pexprProject))
		{
			return false;
		}
	}
	return fBound;
}

// Project outputs keep item order. Dependencies keep the first item that
// reads each column, including outer references and shared operands.
BOOL
CDSLProjMatcher::FBindProjectColumns(CExpression *list, const CDSLSymbol *attrs,
	const CDSLSymbol *schema, CDSLModel *model) const
{
	if (!CDSLExprListUtils::FProjectList(list)) return false;
	CAutoRef<CColRefArray> inputs(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CColRefArray> outputs(GPOS_NEW(m_mp) CColRefArray(m_mp, list->Arity()));
	// An individual scalar already reports a set of distinct dependencies.
	CAutoRef<CBitSet> seen(list->Arity() > 1 ? GPOS_NEW(m_mp) CBitSet(m_mp) : nullptr);
	for (ULONG i = 0; i < list->Arity(); ++i)
	{
		auto *item = (*list)[i];
		if (COperator::EopScalarProjectElement != item->Pop()->Eopid() || 1 != item->Arity())
			return false;
		outputs->Append(CScalarProjectElement::PopConvert(item->Pop())->Pcr());
		CColRefSetIter used(*(*item)[0]->DeriveUsedColumns());
		while (used.Advance())
		{
			auto *column = used.Pcr();
			if (!seen.Value() || !seen->ExchangeSet(column->Id())) inputs->Append(column);
		}
	}
	return model->FBind(attrs, inputs.Value()) && model->FBind(schema, outputs.Value());
}

BOOL
CDSLProjMatcher::FMatch(const CDSLOp *pop, CExpression *project, CDSLModel *model) const
{
	GPOS_ASSERT(pop && EdslopProj == pop->Edslop() && project);
	if (1 != pop->UlChildren() || !pop->Pdrgpsym()) return false;
	const auto &slots = *pop->Pdrgpsym();
	const auto *rule = m_pmatcher->Prule();
	if (!rule || !rule->FUsesTypedBindings())
		return 2 == slots.Size() && FMatchLegacyProjection(pop, project, model);
	if (2 != slots.Size() && 3 != slots.Size()) return false;

	// ORCA can implement membership column pruning through required columns.
	// Bind the corresponding ordered identity program before matching the child.
	const auto kind = project->Pop()->Eopid();
	if ((COperator::EopLogicalLeftSemiJoin == kind || COperator::EopLogicalSelect == kind) &&
		EdslopInSubFilter == (*pop)[0]->Edslop())
	{
		CAutoRef<CColRefArray> columns(project->DeriveOutputColumns()->Pdrgpcr(m_mp));
		CAutoRef<CExpression> view(CDSLMatchView::PexprColumnProject(m_mp, project, columns.Value()));
		if (!view.Value() || !FMatch(pop, view.Value(), model)) return false;
		project->AddRef();
		return model->FSetVirtualIdentityProj(slots[1], project);
	}

	return COperator::EopLogicalProject == kind && 2 == project->Arity() &&
		CDSLExprListUtils::FTypedProjectList((*project)[1]) &&
		CDSLExprListUtils::FRowScalar((*project)[1]) &&
		FMatchProjectList(pop, project, (*project)[0], model);
}

BOOL
CDSLProjMatcher::FMatchProjectList(const CDSLOp *pop, CExpression *project,
	CExpression *input, CDSLModel *model) const
{
	const auto &slots = *pop->Pdrgpsym();
	auto *list = (*project)[1];
	if (!FBindProjectColumns(list, slots[0], slots[1], model) ||
		(3 == slots.Size() && !m_pmatcher->FMatchExpression(slots[2], list, model)) ||
		!m_pmatcher->FMatch((*pop)[0], input, model))
		return false;

	// Explicit lists also need the Project to distinguish local and outer reads.
	if (3 == slots.Size())
	{
		project->AddRef();
		if (!model->FSetProjectListCarrier(slots[2], project)) return false;
	}
	list->AddRef();
	return model->FSetProjList(slots[1], list);
}

BOOL
CDSLProjMatcher::FMatchMembershipInput(const CDSLOp *membership, CExpression *input,
									   CColRefArray *selected, CDSLModel *model) const
{
	const BOOL is_in = EdslopInSubFilter == membership->Edslop();
	if (!input->Pop()->FLogical() || nullptr == selected || 0 == selected->Size() ||
		(!is_in && 1 != selected->Size()))
		return false;
	const auto supplies_selected = [selected](CExpression *relation) {
		const CColRefSet *outputs = relation->DeriveOutputColumns();
		for (ULONG i = 0; i < selected->Size(); ++i)
			if (!outputs->FMember((*selected)[i])) return false;
		return true;
	};
	if (!supplies_selected(input)) return false;

	const CDSLOp *inner = (*membership)[1];
	// A membership test can stop early once the blocking DISTINCT is removed.
	if (EdslopProj == inner->Edslop() && inner->FDistinct() &&
		!dslproperties::FQueryDemandInsensitive(input)) return false;
	const BOOL typed = nullptr != m_pmatcher->Prule() &&
		m_pmatcher->Prule()->FUsesTypedBindings();
	if (EdslopProj != inner->Edslop() || inner->FDistinct())
	{
		// A bare typed IN input supplies the key through its single value column.
		if (is_in && typed && (1 != selected->Size() ||
			!CDSLMatchView::FSingleValueOutput(input, (*selected)[0]))) return false;
		return m_pmatcher->FMatch(inner, input, model);
	}
	if (!typed)
	{
		CExpression *child = input;
		while (COperator::EopLogicalProject == child->Pop()->Eopid())
		{
			if (2 != child->Arity() || !CDSLExprListUtils::FRowScalar((*child)[1])) return false;
			if (!supplies_selected((*child)[0])) break;
			if (!dslproperties::FQueryDemandInsensitive((*child)[1])) return false;
			child = (*child)[0];
		}
		if (COperator::EopLogicalProject != child->Pop()->Eopid())
			return model->FBind((*inner->Pdrgpsym())[0], selected) &&
				model->FBind((*inner->Pdrgpsym())[1], selected) &&
				m_pmatcher->FMatch((*inner)[0], child, model);
	}
	// The quantifier selects these columns even when an intervening Project
	// defines other values. Keep that Project below the selected-column view.
	CAutoRef<CExpression> view(CDSLMatchView::PexprColumnProject(m_mp, input, selected));
	return nullptr != view.Value() && m_pmatcher->FMatch(inner, view.Value(), model);
}

BOOL
CDSLProjMatcher::FMatchDistinct(const CDSLOp *pop, CExpression *group,
								CDSLModel *model) const
{
	const CDSLRule *rule = m_pmatcher->Prule();
	// Removing DISTINCT also removes evaluation of the grouping operators.
	if (rule && pop == rule->PfragSrc()->PopRoot() &&
		!rule->PfragTgt()->PopRoot()->FDistinct() &&
		(COperator::EopLogicalGbAgg == group->Pop()->Eopid() ||
		 COperator::EopLogicalGbAggDeduplicate == group->Pop()->Eopid()) &&
		2 == group->Arity() && 0 == (*group)[1]->Arity() &&
		!dslproperties::FGroupingKeysSafeForRewrite(m_mp, group))
		return false;
	const BOOL typed = nullptr != rule && rule->FUsesTypedBindings();
	const BOOL matched = typed ? FMatchDistinctProgram(pop, group, model)
		: CDSLAggMatcher(m_mp, m_pmatcher).FMatch(pop, group, model);
	if (!matched || 1 != pop->UlChildren() || EdslopProj != (*pop)[0]->Edslop() ||
		!(*pop)[0]->FDistinct() || COperator::EopLogicalGbAgg != group->Pop()->Eopid() ||
		2 != group->Arity() || 0 != (*group)[1]->Arity())
		return matched;

	CExpression *inner = CDSLMatchView::PexprDedupInput(group);
	if (COperator::EopLogicalGbAgg != inner->Pop()->Eopid() ||
		2 != inner->Arity() || 0 != (*inner)[1]->Arity())
		return true;
	// The proof sees the evaluations in an explicit SELECT program.
	// Its opaque relational input starts below the captured Project.
	const auto *slots = (*pop)[0]->Pdrgpsym();
	CExpression *project = typed && 3 == slots->Size()
		? model->PexprProjectListCarrier((*slots)[2]) : nullptr;
	return dslproperties::FCanDiscardGroupingKeys(m_mp, inner,
		CLogicalGbAgg::PopConvert(group->Pop())->Pdrgpcr(), project);
}

BOOL
CDSLProjMatcher::FDistinctCarrier(COperator::EOperatorId op)
{
	return op == COperator::EopLogicalGbAgg || op == COperator::EopLogicalGbAggDeduplicate ||
		op == COperator::EopLogicalLeftSemiJoin;
}

BOOL
CDSLProjMatcher::FMatchDistinctProgram(const CDSLOp *popProj, CExpression *pexprAgg,
								CDSLModel *pmodel) const
{
	if (!FDistinctCarrier(pexprAgg->Pop()->Eopid())) return false;
	// Share the column-only SemiJoin identity and aggregate DISTINCT views.
	if (COperator::EopLogicalLeftSemiJoin == pexprAgg->Pop()->Eopid() ||
		(2 == popProj->Pdrgpsym()->Size() &&
		 COperator::EopLogicalGbAgg == pexprAgg->Pop()->Eopid() && 2 == pexprAgg->Arity() &&
		 0 != (*pexprAgg)[1]->Arity()))
		return CDSLAggMatcher(m_mp, m_pmatcher).FMatch(popProj, pexprAgg, pmodel);
	if (2 != pexprAgg->Arity() ||
		COperator::EopScalarProjectList != (*pexprAgg)[1]->Pop()->Eopid() ||
		0 != (*pexprAgg)[1]->Arity())
		return false;
	CLogicalGbAgg *agg = CLogicalGbAgg::PopConvert(pexprAgg->Pop());
	const CDSLRule *rule = m_pmatcher->Prule();
	// Retain the legacy dedup promise guard: a provenance-marked root may be
	// consumed by a DISTINCT-preserving rule, but not dropped in its own group.
	// Nested captures still describe the complete Global dedup.
	if (nullptr != rule && popProj == rule->PfragSrc()->PopRoot() &&
		!rule->PfragTgt()->PopRoot()->FDistinct() && nullptr != agg->PdrgpcrMinimal())
		return false;
	// Global aggregation with no keys emits a row on empty input, unlike
	// DISTINCT. Local/intermediate aggregation is not a relational DISTINCT.
	if (COperator::EgbaggtypeGlobal != agg->Egbaggtype() || 0 == agg->Pdrgpcr()->Size())
		return false;
	CAutoRef<CColRefArray> columns(CDSLColumnDomain::PdrgpcrGroupingColumns(m_mp, agg->Pdrgpcr()));
	CColRefArray *keys = columns.Value();
	const auto *target = rule->PfragTgt()->PopRoot();
	const BOOL keepsDistinctRoot = popProj == rule->PfragSrc()->PopRoot() &&
		EdslopProj == target->Edslop() && target->FDistinct();
	if (nullptr != pexprAgg->Pgexpr() && !keepsDistinctRoot)
	{
		// Hidden grouping keys can stay inside a root DISTINCT. Exposing them
		// as projection results requires them to exist in the Memo row.
		const CColRefSet *outputs = pexprAgg->DeriveOutputColumns();
		for (ULONG i = 0; i < keys->Size(); ++i)
			if (!outputs->FMember((*keys)[i]))
				return false;
	}
	// A complete DISTINCT sees the same input before or after native partial
	// deduplication. Use the shared view so typed and legacy rules do not
	// reconstruct different Global(Local(...)) chains for the same source.
	CExpression *input = CDSLMatchView::PexprDedupInput(pexprAgg);
	const auto &slots = *popProj->Pdrgpsym();
	// A column-only DISTINCT reads and emits the same ordered, unique keys.
	// Match the input before materializing its identity list for the target.
	if (2 == slots.Size() &&
		(1 != popProj->UlChildren() || !pmodel->FBind(slots[0], keys) ||
		 !pmodel->FBind(slots[1], keys) || !m_pmatcher->FMatch((*popProj)[0], input, pmodel)))
		return false;
	CExpression *computed = nullptr;
	if (3 == slots.Size() &&
		COperator::EopLogicalProject == input->Pop()->Eopid() &&
		2 == input->Arity() &&
		COperator::EopScalarProjectList == (*input)[1]->Pop()->Eopid() &&
		!(*input)[1]->DeriveHasNonScalarFunction() &&
		!(*input)[1]->DeriveHasSubquery() &&
		(*input)[0]->DeriveOutputColumns()->ContainsAll(
			(*input)[1]->DeriveUsedColumns()))
	{
		// Only absorb a complete SELECT list in its original evaluation order.
		// Unselected expressions (including errors) must stay in the input.
		ULONG next = 0;
		for (ULONG i = 0; i < keys->Size() && next < (*input)[1]->Arity(); ++i)
			if ((*keys)[i] == CScalarProjectElement::PopConvert(
					(*(*input)[1])[next]->Pop())->Pcr())
				++next;
		if (next == (*input)[1]->Arity())
		{
			computed = (*input)[1];
			input = (*input)[0];
		}
	}
	CExpressionArray *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	ULONG next = 0;
	for (ULONG i = 0; i < keys->Size(); ++i)
	{
		if (nullptr != computed && next < computed->Arity() &&
			(*keys)[i] == CScalarProjectElement::PopConvert((*computed)[next]->Pop())->Pcr())
		{
			(*computed)[next]->AddRef();
			items->Append((*computed)[next++]);
		}
		else
			items->Append(GPOS_NEW(m_mp) CExpression(m_mp,
				GPOS_NEW(m_mp) CScalarProjectElement(m_mp, (*keys)[i]),
				GPOS_NEW(m_mp) CExpression(m_mp,
					GPOS_NEW(m_mp) CScalarIdent(m_mp, (*keys)[i]))));
	}
	auto *list = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), items);
	if (2 == slots.Size())
	{
		if (!pmodel->FSetProjList(slots[1], list)) return false;
	}
	else
	{
		input->AddRef();
		CAutoRef<CExpression> projection(GPOS_NEW(m_mp) CExpression(m_mp,
			GPOS_NEW(m_mp) CLogicalProject(m_mp), input, list));
		const BOOL matched = FMatch(popProj, projection.Value(), pmodel);
		if (!matched || computed) return matched;
	}
	// The column-only SELECT list is a view of grouping keys, not an actual
	// Project. Preserve that identity when a target removes DISTINCT, without
	// discarding a captured computation or changing its evaluation order.
	pexprAgg->AddRef();
	return pmodel->FSetVirtualIdentityProj(slots[1], pexprAgg);
}

// EOF
