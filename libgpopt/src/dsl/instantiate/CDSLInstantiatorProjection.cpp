//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLInstantiatorProjection.cpp
// Projection and aggregate builders, including their existing compatibility views.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/operators/CExpressionUtils.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "CDSLInstantiatorUtils.h"

#include "../ir/CDSLAggSymbols.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CKeyCollection.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGbAggDeduplicate.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{

// A SetOp's explicit input vector and output schema define an ordered SELECT
// program. Merely having two equally sized column vectors does not.
const CDSLOp *
PopSetProjectionSource(const CDSLOp *pop, const CDSLSymbol *attrs,
					   const CDSLSymbol *schema)
{
	if ((EdslopUnion == pop->Edslop() || EdslopIntersect == pop->Edslop() ||
		 EdslopExcept == pop->Edslop()) && nullptr != pop->Pdrgpsym() &&
		4 == pop->Pdrgpsym()->Size() && (*pop->Pdrgpsym())[1] == schema &&
		((*pop->Pdrgpsym())[2] == attrs || (*pop->Pdrgpsym())[3] == attrs))
		return pop;
	for (ULONG i = 0; i < pop->UlChildren(); ++i)
	{
		const CDSLOp *found = PopSetProjectionSource((*pop)[i], attrs, schema);
		if (nullptr != found)
			return found;
	}
	return nullptr;
}

BOOL
FColArraysSameSet(CMemoryPool *mp, const CColRefArray *pdrgpcrFirst,
				  const CColRefArray *pdrgpcrSecond)
{
	CColRefSet *pcrsFirst = GPOS_NEW(mp) CColRefSet(mp);
	CColRefSet *pcrsSecond = GPOS_NEW(mp) CColRefSet(mp);
	pcrsFirst->Include(const_cast<CColRefArray *>(pdrgpcrFirst));
	pcrsSecond->Include(const_cast<CColRefArray *>(pdrgpcrSecond));
	BOOL fEqual = pcrsFirst->Equals(pcrsSecond);
	pcrsFirst->Release();
	pcrsSecond->Release();
	return fEqual;
}

// Both regular and semi-join dedup operators implement DISTINCT. Reusing a
// same-key global dedup is idempotence, not a bound on rule application depth.
BOOL
FSameGlobalDedup(CMemoryPool *mp, CExpression *expression,
				 CColRefArray *grouping)
{
	const auto id = expression->Pop()->Eopid();
	if ((COperator::EopLogicalGbAgg != id &&
		 COperator::EopLogicalGbAggDeduplicate != id) ||
		2 != expression->Arity() ||
		COperator::EopScalarProjectList != (*expression)[1]->Pop()->Eopid() ||
		0 != (*expression)[1]->Arity())
		return false;
	const auto *aggregate = CLogicalGbAgg::PopConvert(expression->Pop());
	return aggregate->FGlobal() &&
		FColArraysSameSet(mp, aggregate->Pdrgpcr(), grouping);
}

// A restricted grouping schema can keep the captured semijoin key only when
// it is still a non-null unique key of the input to this DISTINCT.
CLogicalGbAgg *
PopRestrictedDedup(CMemoryPool *mp, const CDSLRule *rule, const CDSLModel *model,
                   const CDSLSymbol *schema, CColRefArray *columns, CExpression *input)
{
	for (ULONG j = 0; j < rule->Pdrgpcon()->Size(); ++j)
	{
		const auto *constraint = (*rule->Pdrgpcon())[j];
		const auto *symbols = constraint->Pdrgpsym();
		if (EdslconAttrsIntersect != constraint->Edslcon() || (*symbols)[0] != schema ||
			EdslsymSchema != (*symbols)[1]->Esymkind())
			continue;
		auto *capture = model->PexprVirtualIdentityProj((*symbols)[1]);
		if (nullptr == capture ||
			COperator::EopLogicalGbAggDeduplicate != capture->Pop()->Eopid())
			continue;
		auto *op = CLogicalGbAggDeduplicate::PopConvert(capture->Pop());
		auto *key = op->PdrgpcrKeys();
		const auto *inputKeys = input->DeriveKeyCollection();
		if (!op->FGlobal() || op->FGeneratesDuplicates() || !key->Size() ||
			nullptr == inputKeys || !FColSetContainsArray(input->DeriveNotNullColumns(), key))
			continue;
		CAutoRef<CColRefSet> keySet(GPOS_NEW(mp) CColRefSet(mp));
		keySet->Include(key);
		if (!inputKeys->FKey(keySet.Value(), false))
			continue;
		for (ULONG i = 0; i < key->Size(); ++i)
			if (gpos::ulong_max == columns->IndexOf((*key)[i])) return nullptr;
		key->AddRef();
		columns->AddRef();
		return GPOS_NEW(mp) CLogicalGbAggDeduplicate(mp, columns, COperator::EgbaggtypeGlobal, key);
	}
	return nullptr;
}

BOOL
FGroupingColumnsMatch(CMemoryPool *mp, CColRefArray *declared, CColRefArray *bound)
{
	if (declared->Size() <= bound->Size())
		return CColRef::Equals(declared, bound);
	CAutoRef<CColRefArray> columns(CDSLColumnDomain::PdrgpcrGroupingColumns(mp, declared));
	return CColRef::Equals(columns.Value(), bound);
}

// Removing pure grouping layers changes multiplicities, but preserves all
// tuples of the surviving keys, including functional dependencies among them.
CExpression *
PexprGroupingInput(CMemoryPool *mp, CExpression *source, CExpression *child, CColRefArray *keys)
{
	if (nullptr == source || COperator::EopLogicalGbAgg != source->Pop()->Eopid() ||
		2 != source->Arity() || 0 != (*source)[1]->Arity())
		return nullptr;
	const auto *agg = CLogicalGbAgg::PopConvert(source->Pop());
	if (!agg->FGlobal() || !FGroupingColumnsMatch(mp, agg->Pdrgpcr(), keys))
		return nullptr;
	CExpression *input = CDSLMatchView::PexprDedupInput(source);
	const BOOL unsplitOuter = input == (*source)[0];
	// Rebuilding an unchanged input must not invent a minimal grouping key.
	if (input != child && input->Matches(child))
		input = child;
	while (input != child)
	{
		if (COperator::EopLogicalGbAgg != input->Pop()->Eopid() ||
			2 != input->Arity() || 0 != (*input)[1]->Arity() ||
			!CLogicalGbAgg::PopConvert(input->Pop())->FGlobal())
			return nullptr;
		const auto *groupKeys = CLogicalGbAgg::PopConvert(input->Pop())->Pdrgpcr();
		for (ULONG i = 0; i < keys->Size(); ++i)
			if (gpos::ulong_max == groupKeys->IndexOf((*keys)[i])) return nullptr;
		CExpression *stage = (*input)[0];
		input = CDSLMatchView::PexprDedupInput(input);
		// Keep the actual input of the removed Global, including its partial stage.
		if (input == child)
		{
			if (unsplitOuter) input = stage;
			break;
		}
	}
	// Removing a group must preserve the owner of each retained column.
	const CColRefSet *oldOutputs = (*source)[0]->DeriveOutputColumns();
	const CColRefSet *newOutputs = input->DeriveOutputColumns();
	for (ULONG i = 0; i < keys->Size(); ++i)
		if (oldOutputs->FMember((*keys)[i]) != newOutputs->FMember((*keys)[i]))
			return nullptr;
	return input;
}

// A project list made exclusively of column references can be deduplicated on
// those referenced columns directly. Besides avoiding a redundant Project, this
// preserves the dependency columns that existing parents may still require.
// Any non-leaf scalar must instead be evaluated before deduplication.
BOOL
FProjectListIsColumnOnly(const CExpression *pexprProjectList)
{
	if (nullptr == pexprProjectList ||
		COperator::EopScalarProjectList != pexprProjectList->Pop()->Eopid())
	{
		return false;
	}
	for (ULONG ul = 0; ul < pexprProjectList->Arity(); ul++)
	{
		CExpression *pexprElem = (*pexprProjectList)[ul];
		if (COperator::EopScalarProjectElement != pexprElem->Pop()->Eopid() ||
			1 != pexprElem->Arity() ||
			COperator::EopScalarIdent != (*pexprElem)[0]->Pop()->Eopid())
		{
			return false;
		}
	}
	return true;
}

// Copy a recorded LogicalLimit chain while replacing its deepest relational
// child. Operators retain their exact order specs/global flags and scalar
// offset/count expressions; the recorded source tree itself is never mutated.
CExpression *
PexprRestoreLimitShell(CMemoryPool *mp, CExpression *pexprShell,
					   CExpression *pexprChild)
{
	GPOS_ASSERT(COperator::EopLogicalLimit == pexprShell->Pop()->Eopid());
	GPOS_ASSERT(3 == pexprShell->Arity());

	CExpression *pexprRestoredChild = nullptr;
	if (COperator::EopLogicalLimit == (*pexprShell)[0]->Pop()->Eopid() &&
		3 == (*pexprShell)[0]->Arity())
	{
		pexprRestoredChild =
			PexprRestoreLimitShell(mp, (*pexprShell)[0], pexprChild);
	}
	else
	{
		pexprChild->AddRef();
		pexprRestoredChild = pexprChild;
	}
	pexprShell->Pop()->AddRef();
	(*pexprShell)[1]->AddRef();
	(*pexprShell)[2]->AddRef();
	return GPOS_NEW(mp) CExpression(mp, pexprShell->Pop(),
									pexprRestoredChild, (*pexprShell)[1],
									(*pexprShell)[2]);
}

// Remap only the scalar inputs of a project list. Project-element operators
// define the shell's stable output schema and must not be substituted merely
// because an equivalent input column is selected by the target rule.
CExpression *
PexprRemapProjectListInputs(CMemoryPool *mp, CExpression *pexprList,
							 UlongToColRefMap *colref_mapping)
{
	if (COperator::EopScalarProjectList != pexprList->Pop()->Eopid())
	{
		return nullptr;
	}

	CExpressionArray *pdrgpexprElems = GPOS_NEW(mp) CExpressionArray(mp);
	for (ULONG ul = 0; ul < pexprList->Arity(); ul++)
	{
		CExpression *pexprElem = (*pexprList)[ul];
		if (COperator::EopScalarProjectElement !=
				pexprElem->Pop()->Eopid() ||
			1 != pexprElem->Arity())
		{
			pdrgpexprElems->Release();
			return nullptr;
		}
		CExpression *pexprScalar =
			PexprRemapPredicate(mp, (*pexprElem)[0], colref_mapping);
		pexprElem->Pop()->AddRef();
		pdrgpexprElems->Append(GPOS_NEW(mp) CExpression(
			mp, pexprElem->Pop(), pexprScalar));
	}
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprElems);
}


// A GbAgg grouping CColRef is both an input identity and an output identity.
// Replacing it in the operator would leak the target-side column into the
// parent memo group. When a rewritten child no longer produces a grouping
// column, define that stable source identity from its mapped target column in a
// projection below the aggregate instead. The projection is omitted when all
// grouping identities remain available.
CExpression *
PexprEnsureAggGroupingColumns(CMemoryPool *mp, CExpression *pexprChild,
							  CColRefArray *pdrgpcrGrouping,
							  UlongToColRefMap *colref_mapping)
{
	CColRefSet *pcrsChild = pexprChild->DeriveOutputColumns();
	CExpressionArray *pdrgpexprElems = GPOS_NEW(mp) CExpressionArray(mp);
	for (ULONG ul = 0; ul < pdrgpcrGrouping->Size(); ul++)
	{
		CColRef *pcrSource = (*pdrgpcrGrouping)[ul];
		if (pcrsChild->FMember(pcrSource))
		{
			continue;
		}

		const ULONG ulSourceId = pcrSource->Id();
		CColRef *pcrTarget = colref_mapping->Find(&ulSourceId);
		if (nullptr == pcrTarget || !pcrsChild->FMember(pcrTarget) ||
			!pcrSource->RetrieveType()->MDId()->Equals(
				pcrTarget->RetrieveType()->MDId()) ||
			pcrSource->TypeModifier() != pcrTarget->TypeModifier())
		{
			pdrgpexprElems->Release();
			return nullptr;
		}

		CExpression *pexprIdent = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarIdent(mp, pcrTarget));
		pdrgpexprElems->Append(GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarProjectElement(mp, pcrSource),
			pexprIdent));
	}

	if (0 == pdrgpexprElems->Size())
	{
		pdrgpexprElems->Release();
		pexprChild->AddRef();
		return pexprChild;
	}

	CExpression *pexprList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprElems);
	pexprChild->AddRef();
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), pexprChild, pexprList);
}

// Restore Project(GbAgg(...)) around a rewritten deepest input. Aggregate
// scalar arguments follow the target attrs, while grouping and project-element
// output identities remain the source schema exposed to parent operators.
CExpression *
PexprRestoreProjectAggShell(CMemoryPool *mp, CExpression *pexprShell,
							CExpression *pexprChild,
							UlongToColRefMap *colref_mapping)
{
	const COperator::EOperatorId eopid = pexprShell->Pop()->Eopid();
	GPOS_ASSERT(COperator::EopLogicalProject == eopid ||
				COperator::EopLogicalGbAgg == eopid);
	GPOS_ASSERT(2 == pexprShell->Arity());

	CExpression *pexprRestoredChild = nullptr;
	if (COperator::EopLogicalGbAgg == (*pexprShell)[0]->Pop()->Eopid())
	{
		pexprRestoredChild = PexprRestoreProjectAggShell(
			mp, (*pexprShell)[0], pexprChild, colref_mapping);
	}
	else
	{
		pexprChild->AddRef();
		pexprRestoredChild = pexprChild;
	}
	if (nullptr == pexprRestoredChild)
	{
		return nullptr;
	}

	COperator *popRestored = nullptr;
	if (COperator::EopLogicalGbAgg == eopid)
	{
		CLogicalGbAgg *popGbAgg =
			CLogicalGbAgg::PopConvert(pexprShell->Pop());
		CExpression *pexprGroupingChild = PexprEnsureAggGroupingColumns(
			mp, pexprRestoredChild, popGbAgg->Pdrgpcr(), colref_mapping);
		pexprRestoredChild->Release();
		pexprRestoredChild = pexprGroupingChild;
		if (nullptr == pexprRestoredChild)
		{
			return nullptr;
		}
		pexprShell->Pop()->AddRef();
		popRestored = pexprShell->Pop();
	}
	else
	{
		pexprShell->Pop()->AddRef();
		popRestored = pexprShell->Pop();
	}

	CExpression *pexprList = nullptr;
	// A restored aggregate exposes its stable source identities again, so an
	// outer Project should keep using its original scalar inputs when they are
	// available. Aggregate arguments, by contrast, consume the rewritten child
	// and must follow the target-side mapping.
	if (COperator::EopLogicalProject == eopid &&
		pexprRestoredChild->DeriveOutputColumns()->ContainsAll(
			(*pexprShell)[1]->DeriveUsedColumns()))
	{
		(*pexprShell)[1]->AddRef();
		pexprList = (*pexprShell)[1];
	}
	else
	{
		pexprList = PexprRemapProjectListInputs(
			mp, (*pexprShell)[1], colref_mapping);
	}
	if (nullptr == pexprList ||
		!pexprRestoredChild->DeriveOutputColumns()->ContainsAll(
			pexprList->DeriveUsedColumns()))
	{
		CRefCount::SafeRelease(pexprList);
		popRestored->Release();
		pexprRestoredChild->Release();
		return nullptr;
	}
	return GPOS_NEW(mp) CExpression(mp, popRestored,
									pexprRestoredChild, pexprList);
}
}  // namespace

// Column substitution can turn an alias into x := x. Project is compute-scalar
// in ORCA: x already passes through from the child and must not be redefined.
// Consume both arguments, preserving the original list when no alias changes.
CExpression *
gpopt::dslinstantiator::PexprProjectWithoutSelfAliases(CMemoryPool *mp, CExpression *child,
								 CExpression *list)
{
	CExpressionArray *elements = GPOS_NEW(mp) CExpressionArray(mp);
	for (ULONG ul = 0; ul < list->Arity(); ul++)
	{
		CExpression *element = (*list)[ul];
		CColRef *output = CScalarProjectElement::PopConvert(element->Pop())->Pcr();
		if (COperator::EopScalarIdent == (*element)[0]->Pop()->Eopid() &&
			output == CScalarIdent::PopConvert((*element)[0]->Pop())->Pcr())
		{
			if (!child->DeriveOutputColumns()->FMember(output))
			{
				elements->Release();
				list->Release();
				child->Release();
				return nullptr;
			}
			continue;
		}
		element->AddRef();
		elements->Append(element);
	}
	if (elements->Size() != list->Arity())
	{
		list->Release();
		list = GPOS_NEW(mp) CExpression(
			mp, GPOS_NEW(mp) CScalarProjectList(mp), elements);
	}
	else
	{
		elements->Release();
	}
	// An empty Project is an identity carrier, not another computation. Keep
	// one carrier for its interface, without stacking it on an identical one.
	if (0 == list->Arity() && COperator::EopLogicalProject == child->Pop()->Eopid() &&
		2 == child->Arity() && 0 == (*child)[1]->Arity())
	{
		list->Release();
		return child;
	}
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), child, list);
}

CExpression *
CDSLInstantiator::PexprApplyMinimalGrouping(const CDSLSymbol *attrs,
	const CDSLSymbol *schema, CExpression *group) const
{
	if (nullptr == m_prule)
		return group;
	const auto *constraints = m_prule->Pdrgpcon();
	for (ULONG i = 0; i < constraints->Size(); ++i)
	{
		const auto *constraint = (*constraints)[i];
		const auto *symbols = constraint->Pdrgpsym();
		if (EdslconMinimalGrouping != constraint->Edslcon() || 2 != symbols->Size() ||
			PsymResolve((*symbols)[0]) != attrs || PsymResolve((*symbols)[1]) != schema)
			continue;
		auto *agg = CLogicalGbAgg::PopConvert(group->Pop());
		auto *keys = agg->Pdrgpcr();
		auto *minimal = dslproperties::PdrgpcrMinimalGrouping(m_mp, group, keys);
		if (nullptr == minimal)
		{
			group->Release();
			return nullptr;
		}
		keys->AddRef();
		auto *dqa = agg->PdrgpcrArgDQA();
		if (nullptr != dqa)
			dqa->AddRef();
		auto *op = agg->PopCopyWithAggregateColumns(m_mp, keys, minimal, dqa);
		(*group)[0]->AddRef();
		(*group)[1]->AddRef();
		auto *result = GPOS_NEW(m_mp) CExpression(m_mp, op, (*group)[0], (*group)[1]);
		group->Release();
		return result;
	}
	return group;
}


//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprBuildProj
//
//	@doc:
//		Proj<a s>: rebuild the relational child and the SOURCE-matched project list.
//		The list's project-element operators (and therefore schema/output CColRefs)
//		stay unchanged, while scalar children are remapped positionally from the
//		source Proj attrs to the target Proj attrs. This implements proven equality
//		column substitutions such as projecting the other side of an inner-join
//		equality; merely grafting the old list would report "applied" without doing
//		the requested rewrite.
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprBuildProj(const CDSLOp *pop,
								 const CDSLModel *pmodel) const
{
	if (1 != pop->UlChildren() || nullptr == pop->Pdrgpsym() ||
		(2 != pop->Pdrgpsym()->Size() &&
		 !(m_prule->FUsesTypedBindings() && 3 == pop->Pdrgpsym()->Size())))
	{
		return nullptr;
	}

	CExpression *pexprChild = PexprBuild((*pop)[0], pmodel);
	if (nullptr == pexprChild)
	{
		return nullptr;
	}

	const CDSLSymbol *psymAttrs = PsymResolve((*pop->Pdrgpsym())[0]);
	const CDSLSymbol *psymSchema = PsymResolve((*pop->Pdrgpsym())[1]);
	// A captured two-slot Proj* is pure grouping, even when its keys change.
	// Reuse the common grouping builder and its source-schema restoration.
	// Explicit SELECT programs and computed captures keep the typed path.
	const CDSLOp *group_source = m_prule->FUsesTypedBindings()
		? PopSourceProjForSchema(m_prule->PfragSrc()->PopRoot(), psymSchema) : nullptr;
	CColRefArray *group_attrs = PdrgpcrResolveCols(psymAttrs, pmodel);
	CColRefArray *group_schema = PdrgpcrResolveCols(psymSchema, pmodel);
	CExpression *carrier = pmodel->PexprVirtualIdentityProj(psymSchema);
	const BOOL captured_grouping = nullptr != group_source && pop->FDistinct() &&
		group_source->FDistinct() && 2 == pop->Pdrgpsym()->Size() &&
		2 == group_source->Pdrgpsym()->Size() &&
		nullptr != group_attrs && nullptr != group_schema &&
		(nullptr != carrier ||
		 (psymAttrs == (*group_source->Pdrgpsym())[0] &&
		  CColRef::Equals(group_attrs, group_schema)));
	if (m_prule->FUsesTypedBindings() && !captured_grouping)
	{
		// Captured and rebuilt SELECT programs both carry their own exact
		// dependencies and ordered output identities.
		const CDSLOp *source = PopSourceProjForSchema(
			m_prule->PfragSrc()->PopRoot(), psymSchema);
		CExpression *list = pmodel->PexprProjList(psymSchema);
		if (3 == pop->Pdrgpsym()->Size())
			list = PexprResolveExpr((*pop->Pdrgpsym())[2], pmodel);
		else if (nullptr != list)
			list->AddRef();
		CColRefArray *schema = PdrgpcrResolveCols(psymSchema, pmodel);
		CColRefArray *attrs = PdrgpcrResolveCols(psymAttrs, pmodel);
		if (nullptr == source && nullptr == list && 2 == pop->Pdrgpsym()->Size() &&
			nullptr != attrs && nullptr != schema && attrs->Size() == schema->Size() &&
			nullptr != PopSetProjectionSource(m_prule->PfragSrc()->PopRoot(),
				psymAttrs, psymSchema))
		{
			// Keep a positional rename on the first arm so later rules can
			// still match the remaining UNION ALL at its root.
			auto *set = pmodel->PexprNaryUnionSource(pexprChild);
			if (!pop->FDistinct() && nullptr != set &&
				CColRef::Equals(attrs, CLogicalSetOp::PopConvert(pexprChild->Pop())->PdrgpcrOutput()))
			{
				if (auto *tail = CDSLMatchView::PexprUnionAllTail(m_mp, set, schema))
				{
					pexprChild->Release();
					return tail;
				}
			}
			CExpressionArray *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
			BOOL compatible = true;
			for (ULONG i = 0; compatible && i < schema->Size(); ++i)
			{
				compatible = (*attrs)[i]->RetrieveType()->MDId()->Equals(
					(*schema)[i]->RetrieveType()->MDId()) &&
					(*attrs)[i]->TypeModifier() == (*schema)[i]->TypeModifier();
				if (compatible)
					items->Append(CUtils::PexprScalarProjectElement(m_mp, (*schema)[i],
						CUtils::PexprScalarIdent(m_mp, (*attrs)[i])));
			}
			if (compatible)
			{
				list = GPOS_NEW(m_mp) CExpression(m_mp,
					GPOS_NEW(m_mp) CScalarProjectList(m_mp), items);
			}
			else
				items->Release();
		}
		// Without a captured SELECT program, only an exact ordered column
		// identity is defined. Never infer a computed value or positional alias.
		if ((nullptr == source || nullptr != carrier) &&
			nullptr == list && 2 == pop->Pdrgpsym()->Size() &&
			nullptr != attrs && nullptr != schema && CColRef::Equals(attrs, schema))
		{
			// A grouping key may repeat a column. A scalar list cannot define it twice.
			if (pop->FDistinct() && CUtils::FHasDuplicates(schema))
			{
				if (!FColSetContainsArray(pexprChild->DeriveOutputColumns(), schema))
				{
					pexprChild->Release();
					return nullptr;
				}
				if (FSameGlobalDedup(m_mp, pexprChild, schema))
					return pexprChild;
				schema->AddRef();
				return CUtils::PexprLogicalGbAggGlobal(m_mp, schema, pexprChild,
					GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp)));
			}
			CExpressionArray *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
			for (ULONG i = 0; i < schema->Size(); ++i)
				items->Append(CUtils::PexprScalarProjectElement(m_mp, (*schema)[i],
					CUtils::PexprScalarIdent(m_mp, (*schema)[i])));
			list = GPOS_NEW(m_mp) CExpression(m_mp,
				GPOS_NEW(m_mp) CScalarProjectList(m_mp), items);
		}
		BOOL outputs_match = CDSLExprListUtils::FTypedProjectList(list) &&
			CDSLExprListUtils::FRowScalar(list) &&
			CDSLExprListUtils::FProjectListColumns(m_mp, list, attrs, schema);
		for (ULONG i = 0; outputs_match && i < schema->Size(); ++i)
		{
			CExpression *value = (*(*list)[i])[0];
			outputs_match = !pexprChild->DeriveOutputColumns()->FMember((*schema)[i]) ||
				 (COperator::EopScalarIdent == value->Pop()->Eopid() &&
				  CScalarIdent::PopConvert(value->Pop())->Pcr() == (*schema)[i]);
		}
		if (!outputs_match ||
			!(3 == pop->Pdrgpsym()->Size()
				? FProjectListScope(PsymResolve((*pop->Pdrgpsym())[2]), pmodel,
					list, pexprChild, attrs, schema)
				: pexprChild->DeriveOutputColumns()->ContainsAll(list->DeriveUsedColumns())))
		{
			CRefCount::SafeRelease(list);
			pexprChild->Release();
			return nullptr;
		}
		if (pop->FDistinct() && 0 == schema->Size())
		{
			list->Release();
			// A zero-column DISTINCT returns one empty tuple iff an input exists.
			// LIMIT can stop reading early, so preserve errors and volatile work.
			if (dslproperties::FQueryDemandInsensitive(pexprChild))
				return CExpressionUtils::PexprDistinctEmptyTuple(m_mp, pexprChild);
			pexprChild->Release();
			return nullptr;
		}
		CExpression *project = PexprProjectWithoutSelfAliases(m_mp, pexprChild, list);
		if (nullptr == project || (!pop->FDistinct() &&
			nullptr == carrier))
			return project;
		if (0 == (*project)[1]->Arity())
		{
			pexprChild = (*project)[0];
			pexprChild->AddRef();
			project->Release();
			project = pexprChild;
		}
		if (!pop->FDistinct())
			return project;
		if (FSameGlobalDedup(m_mp, project, schema))
			return project;
		if (auto *dedup = PopRestrictedDedup(m_mp, m_prule, pmodel, psymSchema, schema, project))
			return GPOS_NEW(m_mp) CExpression(m_mp, dedup, project,
				GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp)));
		// DISTINCT declares the grouping columns. It supplies no minimal-key proof.
		schema->AddRef();
		return CUtils::PexprLogicalGbAggGlobal(m_mp, schema, project,
			GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp)));
	}
	if (nullptr != carrier && !pop->FDistinct())
	{
		CColRefArray *pdrgpcrAttrs =
			PdrgpcrResolveCols(psymAttrs, pmodel);
		CColRefArray *pdrgpcrSchema =
			PdrgpcrResolveCols(psymSchema, pmodel);
		CColRefSet *pcrsRequired = GPOS_NEW(m_mp) CColRefSet(m_mp);
		if (nullptr != pdrgpcrSchema)
		{
			pcrsRequired->Include(pdrgpcrSchema);
		}
		const BOOL fIdentity = nullptr != pdrgpcrAttrs &&
			nullptr != pdrgpcrSchema &&
			CColRef::Equals(pdrgpcrAttrs, pdrgpcrSchema) &&
			pexprChild->DeriveOutputColumns()->ContainsAll(pcrsRequired);
		pcrsRequired->Release();
		if (!fIdentity)
		{
			pexprChild->Release();
			return nullptr;
		}
		return pexprChild;
	}
	CExpression *pexprAggShell = pmodel->PexprProjAggShell(psymSchema);
	if (nullptr != pexprAggShell)
	{
		const CDSLOp *popSourceProj = PopSourceProjForSchema(
			m_prule->PfragSrc()->PopRoot(), psymSchema);
		if (nullptr == popSourceProj || nullptr == popSourceProj->Pdrgpsym() ||
			2 != popSourceProj->Pdrgpsym()->Size())
		{
			pexprChild->Release();
			return nullptr;
		}
		CColRefArray *pdrgpcrSourceAttrs = PdrgpcrResolveCols(
			(*popSourceProj->Pdrgpsym())[0], pmodel);
		CColRefArray *pdrgpcrTargetAttrs =
			PdrgpcrResolveCols(psymAttrs, pmodel);
		if (nullptr == pdrgpcrSourceAttrs ||
			nullptr == pdrgpcrTargetAttrs ||
			pdrgpcrSourceAttrs->Size() != pdrgpcrTargetAttrs->Size())
		{
			pexprChild->Release();
			return nullptr;
		}

		UlongToColRefMap *colref_mapping =
			GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
		CColRefSet *pcrsTarget = GPOS_NEW(m_mp) CColRefSet(m_mp);
		BOOL fValid = true;
		for (ULONG ul = 0; fValid && ul < pdrgpcrSourceAttrs->Size(); ul++)
		{
			CColRef *pcrSource = (*pdrgpcrSourceAttrs)[ul];
			CColRef *pcrTarget = (*pdrgpcrTargetAttrs)[ul];
			pcrsTarget->Include(pcrTarget);
			if (!pcrSource->RetrieveType()->MDId()->Equals(
					pcrTarget->RetrieveType()->MDId()) ||
				pcrSource->TypeModifier() != pcrTarget->TypeModifier())
			{
				fValid = false;
				break;
			}
			if (pcrSource == pcrTarget)
			{
				continue;
			}
			const ULONG ulSourceId = pcrSource->Id();
			CColRef *pcrExisting = colref_mapping->Find(&ulSourceId);
			if (nullptr != pcrExisting)
			{
				fValid = pcrExisting == pcrTarget;
				continue;
			}
			BOOL fInserted GPOS_ASSERTS_ONLY = colref_mapping->Insert(
				GPOS_NEW(m_mp) ULONG(ulSourceId), pcrTarget);
			GPOS_ASSERT(fInserted);
		}
		fValid = fValid &&
			pexprChild->DeriveOutputColumns()->ContainsAll(pcrsTarget);
		pcrsTarget->Release();
		if (!fValid)
		{
			colref_mapping->Release();
			pexprChild->Release();
			return nullptr;
		}

		CExpression *pexprRestored = PexprRestoreProjectAggShell(
			m_mp, pexprAggShell, pexprChild, colref_mapping);
		colref_mapping->Release();
		pexprChild->Release();
		return pexprRestored;
	}
	CExpression *pexprLimitShell =
		pmodel->PexprProjLimitShell(psymSchema);
	if (nullptr != pexprLimitShell)
	{
		CExpression *pexprWrapped =
			PexprRestoreLimitShell(m_mp, pexprLimitShell, pexprChild);
		pexprChild->Release();
		pexprChild = pexprWrapped;
	}

	// Proj* is ORCA's pure-dedup Global GbAgg. Unlike the special root-level
	// elimination rule, a Proj* nested in Union/Join must be rebuilt, not dropped.
	if (pop->FDistinct())
	{
		CColRefArray *pdrgpcrAttrsBound =
			PdrgpcrResolveCols(psymAttrs, pmodel);
		CColRefArray *pdrgpcrSchemaBound =
			PdrgpcrResolveCols(psymSchema, pmodel);
		if (nullptr == pdrgpcrAttrsBound || nullptr == pdrgpcrSchemaBound ||
			0 == pdrgpcrSchemaBound->Size() ||
			pdrgpcrAttrsBound->Size() != pdrgpcrSchemaBound->Size())
		{
			pexprChild->Release();
			return nullptr;
		}

		// A target projection can move from a SetOp output into one of its
		// branches. Resolve that positional edge before checking the concrete
		// child: output CColRefs are commonly the first branch's identities and
		// therefore cannot be used directly in later branches.
		CAutoRef<CColRefArray> aMappedAttrs;
		CAutoRef<CColRefArray> aMappedSchema;
		CColRefArray *pdrgpcrAttrs = pdrgpcrAttrsBound;
		CColRefArray *pdrgpcrSchema = pdrgpcrSchemaBound;
		CExpression *pexprBoundProjectList =
			pmodel->PexprProjList(psymSchema);
		CExpression *groupingInput = nullptr;
		if (captured_grouping && nullptr != carrier &&
			COperator::EopLogicalGbAgg == carrier->Pop()->Eopid() &&
			FGroupingColumnsMatch(m_mp, CLogicalGbAgg::PopConvert(carrier->Pop())->Pdrgpcr(), pdrgpcrAttrs) &&
			CColRef::Equals(pdrgpcrAttrs, pdrgpcrSchema) &&
			!FColSetContainsArray((*carrier)[0]->DeriveOutputColumns(), pdrgpcrAttrs))
		{
			// Outer keys belong to the captured scope and have no SetOp input position.
			groupingInput = PexprGroupingInput(m_mp, carrier, pexprChild, pdrgpcrAttrs);
			if (nullptr == groupingInput)
			{
				pexprChild->Release();
				return nullptr;
			}
		}
		const BOOL fMapSetOpPosition = nullptr == groupingInput &&
			(nullptr == pexprBoundProjectList || FProjectListIsColumnOnly(pexprBoundProjectList));
		if (fMapSetOpPosition &&
			!FColSetContainsArray(pexprChild->DeriveOutputColumns(),
								  pdrgpcrAttrsBound))
		{
			aMappedAttrs = PdrgpcrMapToTarget(
				(*pop)[0], pexprChild, pdrgpcrAttrsBound, pmodel);
			pdrgpcrAttrs = aMappedAttrs.Value();
		}
		if (fMapSetOpPosition &&
			!FColSetContainsArray(pexprChild->DeriveOutputColumns(),
								  pdrgpcrSchemaBound))
		{
			aMappedSchema = PdrgpcrMapToTarget(
				(*pop)[0], pexprChild, pdrgpcrSchemaBound, pmodel);
			pdrgpcrSchema = aMappedSchema.Value();
		}
		if (nullptr == pdrgpcrAttrs || nullptr == pdrgpcrSchema ||
			pdrgpcrAttrs->Size() != pdrgpcrSchema->Size())
		{
			pexprChild->Release();
			return nullptr;
		}

		// Proj* over a matched computed Proj means SELECT DISTINCT e(a), not
		// DISTINCT a. Rebuild the exact captured expression list first and group
		// by its output schema. attrs remain the expression dependencies while the
		// saved scalar tree remains the expression itself.
		CExpression *pexprBoundProjList =
			pmodel->PexprProjList(psymSchema);
		if (nullptr != pexprBoundProjList &&
			!FProjectListIsColumnOnly(pexprBoundProjList))
		{
			CExpression *pexprTargetProjList =
				PexprRemapProjectList(psymAttrs, psymSchema, pmodel);
			if (nullptr == pexprTargetProjList ||
				!pexprChild->DeriveOutputColumns()->ContainsAll(
					pexprTargetProjList->DeriveUsedColumns()))
			{
				CRefCount::SafeRelease(pexprTargetProjList);
				pexprChild->Release();
				return nullptr;
			}

			CExpression *pexprProject = PexprProjectWithoutSelfAliases(
				m_mp, pexprChild, pexprTargetProjList);
			if (nullptr == pexprProject)
			{
				return nullptr;
			}
			CColRefSet *pcrsSchema = GPOS_NEW(m_mp) CColRefSet(m_mp);
			pcrsSchema->Include(pdrgpcrSchema);
			const BOOL fSchemaProduced =
				pexprProject->DeriveOutputColumns()->ContainsAll(pcrsSchema);
			pcrsSchema->Release();
			if (!fSchemaProduced)
			{
				pexprProject->Release();
				return nullptr;
			}

			pdrgpcrSchema->AddRef();
			pdrgpcrSchema->AddRef();
			CExpression *pexprEmptyList = GPOS_NEW(m_mp) CExpression(
				m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp),
				GPOS_NEW(m_mp) CExpressionArray(m_mp));
			return GPOS_NEW(m_mp) CExpression(
				m_mp,
				GPOS_NEW(m_mp) CLogicalGbAgg(
					m_mp, pdrgpcrSchema, pdrgpcrSchema,
					COperator::EgbaggtypeGlobal,
					false /* fGeneratesDuplicates */,
					nullptr /* pdrgpcrArgDQA */),
				pexprProject, pexprEmptyList);
		}

		CColRefSet *pcrsChild = pexprChild->DeriveOutputColumns();
		CColRefSet *pcrsGrouping = GPOS_NEW(m_mp) CColRefSet(m_mp);
		// The target attrs may deliberately name an equivalent join-key column
		// while SchemaEq keeps the source projection schema. Proj* has no scalar
		// project list in ORCA; its concrete operation is therefore grouping by
		// the resolved attrs. Requiring attrs == schema rejected precisely these
		// proven column-substitution rules before they could enter the memo.
		pcrsGrouping->Include(pdrgpcrAttrs);
		BOOL fValid = nullptr != groupingInput || pcrsChild->ContainsAll(pcrsGrouping);
		if (!fValid)
		{
			pcrsGrouping->Release();
			pexprChild->Release();
			return nullptr;
		}
		for (ULONG ul = 0; ul < pdrgpcrSchema->Size(); ul++)
		{
			CColRef *pcrOutput = (*pdrgpcrSchema)[ul];
			CColRef *pcrInput = (*pdrgpcrAttrs)[ul];
			if (pcrOutput != pcrInput &&
				(!pcrOutput->RetrieveType()->MDId()->Equals(
					 pcrInput->RetrieveType()->MDId()) ||
				 pcrOutput->TypeModifier() != pcrInput->TypeModifier()))
			{
				pcrsGrouping->Release();
				pexprChild->Release();
				return nullptr;
			}
		}

		if (nullptr == groupingInput && captured_grouping && CColRef::Equals(pdrgpcrAttrs, pdrgpcrSchema))
			groupingInput = PexprGroupingInput(m_mp, carrier, pexprChild, pdrgpcrAttrs);
		// An unchanged input can supply an already-canonical DISTINCT. When
		// removing an intervening group, keep the captured outer operator instead.
		if ((nullptr == groupingInput || (*carrier)[0] == pexprChild) &&
			FSameGlobalDedup(m_mp, pexprChild, pdrgpcrAttrs) &&
			FColSetContainsArray(pexprChild->DeriveOutputColumns(), pdrgpcrSchema))
		{
			pcrsGrouping->Release();
			return pexprChild;
		}

		if (nullptr != groupingInput)
		{
			CExpression *oldInput = (*carrier)[0];
			if (groupingInput != pexprChild)
			{
				groupingInput->AddRef();
				pexprChild->Release();
				pexprChild = groupingInput;
			}
			// Removing a direct global group leaves Select(TRUE) in the native Memo.
			if (oldInput != groupingInput &&
				COperator::EopLogicalGbAgg == oldInput->Pop()->Eopid() &&
				CLogicalGbAgg::PopConvert(oldInput->Pop())->FGlobal())
				pexprChild = CUtils::PexprLogicalSelect(m_mp, pexprChild,
					CUtils::PexprScalarConstBool(m_mp, true));
			pcrsGrouping->Release();
			carrier->Pop()->AddRef();
			(*carrier)[1]->AddRef();
			return PexprApplyMinimalGrouping(psymAttrs, psymSchema,
				GPOS_NEW(m_mp) CExpression(m_mp, carrier->Pop(), pexprChild, (*carrier)[1]));
		}

		pdrgpcrAttrs->AddRef();
		CExpression *pexprEmptyList = GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp),
			GPOS_NEW(m_mp) CExpressionArray(m_mp));
		// Only the outer DISTINCT still groups the set output. Its copies on
		// individual arms need fixed keys to avoid reapplying the same rewrite.
		if (captured_grouping && pop == m_prule->PfragTgt()->PopRoot() &&
			CUtils::FLogicalSetOp(pexprChild->Pop()) &&
			psymAttrs == (*group_source->Pdrgpsym())[0] &&
			CColRef::Equals(pdrgpcrAttrs, pdrgpcrSchema))
		{
			pcrsGrouping->Release();
			return CUtils::PexprLogicalGbAggGlobal(m_mp, pdrgpcrAttrs, pexprChild, pexprEmptyList);
		}
		pdrgpcrAttrs->AddRef();
		CExpression *pexprGbAgg = GPOS_NEW(m_mp) CExpression(
			m_mp,
			GPOS_NEW(m_mp) CLogicalGbAgg(
				m_mp, pdrgpcrAttrs, pdrgpcrAttrs,
				COperator::EgbaggtypeGlobal,
				false /* fGeneratesDuplicates */, nullptr /* pdrgpcrArgDQA */),
			pexprChild, pexprEmptyList);

		if (FColArraysSameSet(m_mp, pdrgpcrAttrs, pdrgpcrSchema))
		{
			pcrsGrouping->Release();
			return pexprGbAgg;
		}

		// Restore the source-visible schema after grouping on substituted keys.
		// CLogicalProject is compute-scalar (not column pruning), but that is
		// sufficient: the memo's required columns request the original schema and
		// the substituted grouping columns may remain as harmless extra outputs.
		CExpressionArray *pdrgpexprPrEl =
			GPOS_NEW(m_mp) CExpressionArray(m_mp);
		for (ULONG ul = 0; ul < pdrgpcrSchema->Size(); ul++)
		{
			CColRef *pcrOutput = (*pdrgpcrSchema)[ul];
			CColRef *pcrInput = (*pdrgpcrAttrs)[ul];
			if (pcrOutput == pcrInput || pcrsGrouping->FMember(pcrOutput))
			{
				continue;
			}
			pdrgpexprPrEl->Append(GPOS_NEW(m_mp) CExpression(
				m_mp, GPOS_NEW(m_mp) CScalarProjectElement(m_mp, pcrOutput),
				GPOS_NEW(m_mp) CExpression(
					m_mp, GPOS_NEW(m_mp) CScalarIdent(m_mp, pcrInput))));
		}
		if (0 == pdrgpexprPrEl->Size())
		{
			pcrsGrouping->Release();
			pdrgpexprPrEl->Release();
			return pexprGbAgg;
		}
		pcrsGrouping->Release();
		CExpression *pexprProjectList = GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), pdrgpexprPrEl);
		return GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalProject(m_mp), pexprGbAgg,
			pexprProjectList);
	}

	CExpression *pexprProjList = pmodel->PexprProjList(psymSchema);
	if (nullptr == pexprProjList)
	{
		// ORCA has no column-pruning logical Project. A target Proj without a
		// matched scalar list is therefore a pass-through view whenever its exact
		// attrs/schema are already produced by the child. This covers both a
		// Proj* -> Proj dedup drop and projections that hide generated columns.
		CColRefArray *pdrgpcrAttrs =
			PdrgpcrResolveCols(psymAttrs, pmodel);
		CColRefArray *pdrgpcrSchema =
			PdrgpcrResolveCols(psymSchema, pmodel);
		if (nullptr == pdrgpcrAttrs || nullptr == pdrgpcrSchema ||
			0 == pdrgpcrSchema->Size() ||
			!FColArraysSameSet(m_mp, pdrgpcrAttrs, pdrgpcrSchema))
		{
			pexprChild->Release();
			return nullptr;
		}

		CColRefSet *pcrsSchema = GPOS_NEW(m_mp) CColRefSet(m_mp);
		pcrsSchema->Include(pdrgpcrSchema);
		const BOOL fContains =
			pexprChild->DeriveOutputColumns()->ContainsAll(pcrsSchema);
		pcrsSchema->Release();
		if (!fContains)
		{
			pexprChild->Release();
			return nullptr;
		}
		return pexprChild;
	}

	CExpression *pexprTargetProjList =
		PexprRemapProjectList(psymAttrs, psymSchema, pmodel);
	if (nullptr == pexprTargetProjList)
	{
		pexprChild->Release();
		return nullptr;
	}

	if (!pexprChild->DeriveOutputColumns()->ContainsAll(
			pexprTargetProjList->DeriveUsedColumns()))
	{
		pexprTargetProjList->Release();
		pexprChild->Release();
		return nullptr;
	}

	return PexprProjectWithoutSelfAliases(m_mp, pexprChild, pexprTargetProjList);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprBuildAgg
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprBuildAgg(const CDSLOp *pop,
								const CDSLModel *pmodel) const
{
	dslir::SAggSymbols symbols;
	if (!dslir::SAggSymbols::FRead(pop, &symbols))
	{
		return nullptr;
	}

	const CDSLSymbol *psymGroup = PsymResolve(symbols.group);
	const CDSLSymbol *psymAggInputs = PsymResolve(symbols.inputs);
	const CDSLSymbol *psymFuncs = PsymResolve(symbols.functions);
	const CDSLSymbol *psymSchema = PsymResolve(symbols.schema);
	const CDSLSymbol *psymHaving = PsymResolve(symbols.having);

	CColRefArray *pdrgpcrGroup =
		PdrgpcrResolveCols(psymGroup, pmodel);
	CColRefArray *pdrgpcrAggInputs =
		PdrgpcrResolveCols(psymAggInputs, pmodel);
	CAutoRef<CExpressionArray> functions(PdrgpexprResolveFunctions(psymFuncs, pmodel));
	CExpressionArray *pdrgpexprFuncs = functions.Value();
	CColRefArray *pdrgpcrSchema =
		PdrgpcrResolveCols(psymSchema, pmodel);
	if (nullptr == pdrgpcrGroup || nullptr == pdrgpcrAggInputs ||
		nullptr == pdrgpexprFuncs || nullptr == pdrgpcrSchema)
	{
		return nullptr;
	}

	// The five-operand form lists aggregate outputs only in its ordered schema.
	CAutoRef<CColRefArray> inferredOutputs;
	CColRefArray *pdrgpcrAggOutputs;
	if (nullptr == symbols.outputs)
	{
		CAutoRef<CColRefSet> grouping(GPOS_NEW(m_mp) CColRefSet(m_mp, pdrgpcrGroup));
		inferredOutputs = CUtils::PdrgpcrExcludeColumns(m_mp, pdrgpcrSchema, grouping.Value());
		pdrgpcrAggOutputs = inferredOutputs.Value();
	}
	else
	{
		pdrgpcrAggOutputs = PdrgpcrResolveCols(PsymResolve(symbols.outputs), pmodel);
	}
	if (nullptr == pdrgpcrAggOutputs ||
		pdrgpcrAggOutputs->Size() != pdrgpexprFuncs->Size())
	{
		return nullptr;
	}

	CExpression *pexprChild = PexprBuild((*pop)[0], pmodel);
	if (nullptr == pexprChild)
	{
		return nullptr;
	}

	CColRefSet *pcrsChild = pexprChild->DeriveOutputColumns();
	CColRefSet *pcrsGroup = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CColRefSet *pcrsFuncInputs = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsGroup->Include(pdrgpcrGroup);
	for (ULONG ul = 0; ul < pdrgpexprFuncs->Size(); ul++)
	{
		CExpression *pexprFunc = (*pdrgpexprFuncs)[ul];
		if (COperator::EopScalarAggFunc != pexprFunc->Pop()->Eopid() ||
			!(*pdrgpcrAggOutputs)[ul]->RetrieveType()->MDId()->Equals(
				CScalarAggFunc::PopConvert(pexprFunc->Pop())->MdidType()) ||
			!CDSLMatchView::FAggFuncMatches(
				m_mp, pop->Edslaggfunc(),
				CScalarAggFunc::PopConvert(pexprFunc->Pop())))
		{
			pcrsGroup->Release();
			pcrsFuncInputs->Release();
			pexprChild->Release();
			return nullptr;
		}
		pcrsFuncInputs->Include(pexprFunc->DeriveUsedColumns());
	}

	CColRefArray *pdrgpcrActualInputs = pcrsFuncInputs->Pdrgpcr(m_mp);
	BOOL fInputsValid = FColArraysSameSet(
		m_mp, pdrgpcrAggInputs, pdrgpcrActualInputs);
	pdrgpcrActualInputs->Release();

	CColRefSet *pcrsExpectedSchema = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CColRefSet *pcrsSchema = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsExpectedSchema->Include(pdrgpcrGroup);
	pcrsExpectedSchema->Include(pdrgpcrAggOutputs);
	pcrsSchema->Include(pdrgpcrSchema);
	// Set equality alone hides repeated or overlapping output identities.
	BOOL fSchemaValid = pcrsExpectedSchema->Equals(pcrsSchema) &&
		pcrsExpectedSchema->Size() ==
			pdrgpcrGroup->Size() + pdrgpcrAggOutputs->Size();

	if (fSchemaValid && m_prule->FUsesTypedBindings())
	{
		// Bindings expose a positional SELECT: keys first, then the aggregate items.
		fSchemaValid = pdrgpcrSchema->Size() == pcrsExpectedSchema->Size();
		ULONG pos = 0;
		for (const CColRefArray *part : {pdrgpcrGroup, pdrgpcrAggOutputs})
		{
			for (ULONG i = 0; fSchemaValid && i < part->Size(); ++i)
			{
				fSchemaValid = (*pdrgpcrSchema)[pos++] == (*part)[i];
			}
		}
	}

	// A second occurrence of Input has fresh column identities. Only use
	// its recorded range-variable map, after validating the declared program.
	const auto copy = m_input_col_maps.find((*pop)[0]);
	CAutoRef<CColRefArray> liveGroup;
	CAutoRef<CExpressionArray> liveFunctions;
	CAutoRef<UlongToColRefMap> groupMap;
	CExpression *pexprSourceAgg = pmodel->PexprAggBinding(psymSchema);
	BOOL fColumnsValid = pcrsChild->ContainsAll(pcrsGroup) && pcrsChild->ContainsAll(pcrsFuncInputs);
	if (!fColumnsValid && pop == m_prule->PfragTgt()->PopRoot() &&
		nullptr != pexprSourceAgg && (*pexprSourceAgg)[0] == pexprChild &&
		pcrsChild->ContainsAll(pcrsGroup))
	{
		// At the matched scope, the original input and its ambient parameters
		// keep their identities. A missing local column cannot become a parameter.
		pcrsFuncInputs->Exclude(pcrsChild);
		const auto *outer = pmodel->PcrsSourceOuter();
		fColumnsValid = nullptr != outer && outer->ContainsAll(pcrsFuncInputs) &&
			(*pexprSourceAgg)[1]->DeriveUsedColumns()->ContainsAll(pcrsFuncInputs);
	}
	if (!fColumnsValid && fInputsValid && fSchemaValid && copy != m_input_col_maps.end())
	{
		liveGroup = CUtils::PdrgpcrRemap(m_mp, pdrgpcrGroup, copy->second, false);
		fColumnsValid = FColSetContainsArray(pcrsChild, liveGroup.Value());
		groupMap = GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
		for (ULONG i = 0; fColumnsValid && i < pdrgpcrGroup->Size(); ++i)
		{
			CColRef *from = (*pdrgpcrGroup)[i];
			CColRef *to = (*liveGroup.Value())[i];
			if (from != to)
			{
				fColumnsValid = !pcrsSchema->FMember(to);
				groupMap->Insert(GPOS_NEW(m_mp) ULONG(from->Id()), to);
			}
		}
		pdrgpcrGroup = liveGroup.Value();
		liveFunctions = GPOS_NEW(m_mp) CExpressionArray(m_mp);
		for (ULONG i = 0; fColumnsValid && i < pdrgpexprFuncs->Size(); ++i)
		{
			CExpression *func = (*pdrgpexprFuncs)[i];
			if (func->DeriveHasSubquery())
			{
				fColumnsValid = false;
				break;
			}
			CExpression *mapped = PexprRemapPredicate(m_mp, func, copy->second);
			liveFunctions->Append(mapped);
			fColumnsValid = pcrsChild->ContainsAll(mapped->DeriveUsedColumns());
		}
		pdrgpexprFuncs = liveFunctions.Value();
	}
	pcrsGroup->Release();
	pcrsFuncInputs->Release();
	pcrsExpectedSchema->Release();
	pcrsSchema->Release();
	if (!fInputsValid || !fSchemaValid || !fColumnsValid)
	{
		pexprChild->Release();
		return nullptr;
	}

	CExpressionArray *pdrgpexprPrEl =
		GPOS_NEW(m_mp) CExpressionArray(m_mp);
	for (ULONG ul = 0; ul < pdrgpexprFuncs->Size(); ul++)
	{
		CExpression *pexprFunc = (*pdrgpexprFuncs)[ul];
		pexprFunc->AddRef();
		pdrgpexprPrEl->Append(GPOS_NEW(m_mp) CExpression(
			m_mp,
			GPOS_NEW(m_mp) CScalarProjectElement(
				m_mp, (*pdrgpcrAggOutputs)[ul]),
			pexprFunc));
	}
	CExpression *pexprAggList = GPOS_NEW(m_mp) CExpression(
		m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), pdrgpexprPrEl);

	// Moving a predicate can enlarge a group. Recheck the output guard on
	// the constructed input, including any remapped aggregate arguments.
	if (symbols.outputs && m_prule->FUsesTypedBindings())
	{
		const auto *outputs = PsymResolve(symbols.outputs);
		for (ULONG i = 0; i < m_prule->Pdrgpcon()->Size(); ++i)
		{
			const auto *guard = (*m_prule->Pdrgpcon())[i];
			if (EdslconErrorFree != guard->Edslcon() ||
				PsymResolve((*guard->Pdrgpsym())[0]) != outputs) continue;
			if (!dslproperties::FAggregateTreeProvablyErrorFree(pexprAggList, pexprChild))
			{
				pexprAggList->Release();
				pexprChild->Release();
				return nullptr;
			}
			break;
		}
	}

	// Rebuild from the semantic (full) grouping set. Preserve minimal-grouping
	// metadata only when the target keeps both that set and the relational child;
	// otherwise it was derived for an old child and may no longer be valid.
	CColRefArray *pdrgpcrMinimal = nullptr;
	if (nullptr != pexprSourceAgg &&
		COperator::EopLogicalGbAgg == pexprSourceAgg->Pop()->Eopid())
	{
		CLogicalGbAgg *popSourceAgg =
			CLogicalGbAgg::PopConvert(pexprSourceAgg->Pop());
		if (nullptr != popSourceAgg->PdrgpcrMinimal() &&
			CColRef::Equals(popSourceAgg->Pdrgpcr(), pdrgpcrGroup) &&
			((*pexprSourceAgg)[0] == pexprChild ||
			 (*pexprSourceAgg)[0]->Matches(pexprChild)))
		{
			pdrgpcrMinimal = popSourceAgg->PdrgpcrMinimal();
			pdrgpcrMinimal->AddRef();
		}
	}
	pdrgpcrGroup->AddRef();
	CLogicalGbAgg *popTargetAgg = nullptr;
	if (nullptr != pexprSourceAgg &&
		COperator::EopLogicalGbAgg == pexprSourceAgg->Pop()->Eopid() &&
		pdrgpcrMinimal == CLogicalGbAgg::PopConvert(pexprSourceAgg->Pop())->PdrgpcrMinimal() &&
		CColRef::Equals(CLogicalGbAgg::PopConvert(pexprSourceAgg->Pop())->Pdrgpcr(), pdrgpcrGroup) &&
		((*pexprSourceAgg)[0] == pexprChild || (*pexprSourceAgg)[0]->Matches(pexprChild)) &&
		(*pexprSourceAgg)[1]->Matches(pexprAggList))
	{
		// An unchanged aggregate body must retain its complete operator identity.
		// The minimal-key constructor alone changes duplicate/stage metadata.
		pdrgpcrGroup->Release();
		CRefCount::SafeRelease(pdrgpcrMinimal);
		popTargetAgg = CLogicalGbAgg::PopConvert(pexprSourceAgg->Pop());
		popTargetAgg->AddRef();
	}
	else if (nullptr == pdrgpcrMinimal)
	{
		popTargetAgg = GPOS_NEW(m_mp) CLogicalGbAgg(
			m_mp, pdrgpcrGroup, COperator::EgbaggtypeGlobal);
	}
	else
	{
		popTargetAgg = GPOS_NEW(m_mp) CLogicalGbAgg(
			m_mp, pdrgpcrGroup, pdrgpcrMinimal,
			COperator::EgbaggtypeGlobal);
	}
	CExpression *pexprResult = GPOS_NEW(m_mp) CExpression(
		m_mp, popTargetAgg, pexprChild, pexprAggList);

	pexprResult = PexprApplyMinimalGrouping(psymGroup, psymSchema, pexprResult);
	if (nullptr == pexprResult)
		return nullptr;

	// HAVING is evaluated on aggregate outputs. Resolve the same typed binding
	// program as Filter, and reject references outside the constructed schema.
	CExpression *pexprHaving = PexprResolvePredicate(psymHaving, pmodel);
	if (nullptr != pexprHaving && nullptr != groupMap.Value())
	{
		CExpression *mapped = pexprHaving->DeriveHasSubquery() ? nullptr
			: PexprRemapPredicate(m_mp, pexprHaving, groupMap.Value());
		pexprHaving->Release();
		pexprHaving = mapped;
	}
	if (nullptr == pexprHaving ||
		!pexprResult->DeriveOutputColumns()->ContainsAll(pexprHaving->DeriveUsedColumns()))
	{
		CRefCount::SafeRelease(pexprHaving);
		pexprResult->Release();
		return nullptr;
	}
	if (!CUtils::FScalarConstTrue(pexprHaving))
	{
		pexprResult = GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp), pexprResult,
			pexprHaving);
	}
	else
	{
		pexprHaving->Release();
		// Applying the empty global group to its own singleton adds no rows or columns.
		if (0 == pdrgpcrGroup->Size() && 0 == pdrgpexprFuncs->Size() &&
			COperator::EopLogicalGbAgg == pexprChild->Pop()->Eopid() &&
			!CLogicalGbAgg::PopConvert(pexprChild->Pop())->FGeneratesDuplicates() &&
			FSameGlobalDedup(m_mp, pexprChild, pdrgpcrGroup))
		{
			pexprChild->AddRef();
			pexprResult->Release();
			return pexprChild;
		}
	}
	return pexprResult;
}
