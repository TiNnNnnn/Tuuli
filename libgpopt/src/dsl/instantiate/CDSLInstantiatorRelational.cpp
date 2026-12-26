//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLInstantiatorRelational.cpp
// Filter, set, order, limit and window builders; no rule scheduling or matching.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "CDSLInstantiatorUtils.h"
#include "gpos/common/CAutoRef.h"

#include "gpopt/base/CColRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CDistributionSpecHashed.h"
#include "gpopt/base/COrderSpec.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalLeftSemiApplyIn.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CLogicalUnion.h"
#include "gpopt/operators/CLogicalUnionAll.h"
#include "gpopt/operators/CLogicalIntersect.h"
#include "gpopt/operators/CLogicalIntersectAll.h"
#include "gpopt/operators/CLogicalDifference.h"
#include "gpopt/operators/CLogicalDifferenceAll.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/optimizer/COptimizerConfig.h"
#include "gpopt/xforms/CXformUtils.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{
BOOL
FGroupedOn(CExpression *expr, const CColRefArray *keys)
{
	if (COperator::EopLogicalGbAgg != expr->Pop()->Eopid())
		return false;
	auto *group = CLogicalGbAgg::PopConvert(expr->Pop());
	return group->FGlobal() && !group->FGeneratesDuplicates() &&
		CColRef::Equals(group->Pdrgpcr(), keys);
}

BOOL
FAddsGrouping(CExpression *binding, CExpression *const *target)
{
	BOOL added = false;
	for (ULONG i = 0; i < 2; ++i)
	{
		if (target[i] == (*binding)[i])
			continue;
		if (COperator::EopLogicalGbAgg != target[i]->Pop()->Eopid() ||
			2 != target[i]->Arity() || (*target[i])[0] != (*binding)[i] ||
			0 != (*target[i])[1]->Arity())
			return false;
		added = true;
	}
	return added;
}

// Apply the optimizer's fan-out limit to the original set, before its binary
// view can turn one grouping pushdown into a sequence of smaller ones.
BOOL
FSetGroupingAllowed(const CDSLModel *model, CExpression *binding,
					const CColRefArray *keys)
{
	auto *source = model->PexprNaryUnionSource((*binding)[1]);
	if (nullptr == source)
		source = binding;
	const auto *hint = COptCtxt::PoctxtFromTLS()->GetOptimizerConfig()->GetHint();
	if (source->Arity() > hint->UlPushGroupByBelowSetopThreshold())
		return false;

	// A synthetic suffix can hide that every original arm already groups on
	// the requested positions. In that case there is no local group to add.
	auto *set = CLogicalSetOp::PopConvert(source->Pop());
	for (ULONG i = 0; i < source->Arity(); ++i)
	{
		auto *op = (*source)[i]->Pop();
		if (COperator::EopLogicalGbAgg != op->Eopid())
			return true;
		auto *group = CLogicalGbAgg::PopConvert(op);
		if (!group->FGlobal() || group->FGeneratesDuplicates() ||
			group->Pdrgpcr()->Size() != keys->Size())
			return true;
		auto *input = (*set->PdrgpdrgpcrInput())[i];
		for (ULONG j = 0; j < keys->Size(); ++j)
		{
			const ULONG pos = set->PdrgpcrOutput()->IndexOf((*keys)[j]);
			if (pos >= input->Size() || (*input)[pos] != (*group->Pdrgpcr())[j])
				return true;
		}
	}
	return false;
}

// Window metadata and expressions must use the rebuilt child's columns, and
// appended outputs must remain fresh even when a captured shell is reused.
BOOL
FWindowColumns(const CLogicalSequenceProject *pop, CExpression *child,
			   CExpression *items)
{
	CColRefSet *output = child->DeriveOutputColumns();
	CColRefSet *defined = items->DeriveDefinedColumns();
	return output->ContainsAll(pop->PcrsLocalUsed()) &&
		output->ContainsAll(items->DeriveUsedColumns()) &&
		defined->Size() == items->Arity() && output->IsDisjoint(defined);
}

BOOL
FContainsGbAgg(const CExpression *pexpr)
{
	if (COperator::EopLogicalGbAgg == pexpr->Pop()->Eopid())
	{
		return true;
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		if (FContainsGbAgg((*pexpr)[ul]))
		{
			return true;
		}
	}
	return false;
}

BOOL
FNullScalarConst(const CExpression *pexpr)
{
	return nullptr != pexpr && COperator::EopScalarConst == pexpr->Pop()->Eopid() &&
		CScalarConst::PopConvert(pexpr->Pop())->GetDatum()->IsNull();
}

// Publish fresh SetOp input ports while retaining the aggregate subtree and its memo identity.
CColRefArray *
PdrgpcrAliasSetOpChild(CMemoryPool *mp, CExpression *&child, CColRefArray *input)
{
	CColumnFactory *factory = COptCtxt::PoctxtFromTLS()->Pcf();
	CAutoRef<UlongToColRefMap> aliases(GPOS_NEW(mp) UlongToColRefMap(mp));
	CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
	CColRefArray *ports = GPOS_NEW(mp) CColRefArray(mp);
	for (ULONG i = 0; i < input->Size(); ++i)
	{
		CColRef *source = (*input)[i];
		ULONG id = source->Id();
		CColRef *alias = aliases->Find(&id);
		if (nullptr == alias)
		{
			alias = factory->PcrCreate(source->RetrieveType(), source->TypeModifier());
			aliases->Insert(GPOS_NEW(mp) ULONG(id), alias);
			items->Append(CUtils::PexprScalarProjectElement(mp, alias,
				CUtils::PexprScalarIdent(mp, source)));
		}
		ports->Append(alias);
	}
	child = CUtils::PexprLogicalProject(mp, child,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items), true);
	return ports;
}

}  // namespace

// Freshen a branch without turning a scan column into a computed column.
// Repeated positions keep the same identity within this branch.
CColRefArray *
CDSLInstantiator::PdrgpcrFreshenSetOpChild(const CDSLOp *slot, CExpression *&child,
										  CColRefArray *input) const
{
	CAutoRef<UlongToColRefMap> mapping(GPOS_NEW(m_mp) UlongToColRefMap(m_mp));
	CColRefArray *fresh = PdrgpcrCopyOutputs(slot, input, mapping.Value());
	CExpression *copy = child->PexprCopyWithRemappedColumns(m_mp, mapping.Value(), false);
	child->Release();
	child = copy;
	return fresh;
}

CExpression *
CDSLInstantiator::PexprBuildFilterPredicate(
	const CDSLOp *popFilter, const CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != m_prule);
	CDSLSymbolArray *pdrgpsymTarget = popFilter->Pdrgpsym();
	if (nullptr == pdrgpsymTarget ||
		(2 != pdrgpsymTarget->Size() && 3 != pdrgpsymTarget->Size()))
	{
		return nullptr;
	}

	const CDSLSymbol *psymSourcePred = PsymResolve((*pdrgpsymTarget)[0]);
	CExpression *pexprBound = pmodel->PexprPred(psymSourcePred);
	if (!m_prule->FUsesTypedBindings() && nullptr != pexprBound && !pmodel->FDerivedBinding(psymSourcePred))
		return PexprLegacyFilterPredicate(pdrgpsymTarget, psymSourcePred, pexprBound, pmodel);

	// Resolve constructed predicates and explicit captured terms without
	// assuming they came from an entire source Filter. Validate the exact
	// declared dependency partitions against the resulting expression.
	CExpression *pexprDerived =
		PexprResolvePredicate((*pdrgpsymTarget)[0], pmodel);
	if (nullptr == pexprDerived)
	{
		return nullptr;
	}
	CColRefSet *pcrsDeclared = GPOS_NEW(m_mp) CColRefSet(m_mp);
	for (ULONG ulPart = 1; ulPart < pdrgpsymTarget->Size(); ulPart++)
	{
		BOOL implicit = false;
		CColRefArray *pdrgpcrPart = PdrgpcrResolveCols(
			(*pdrgpsymTarget)[ulPart], pmodel, 0, &implicit);
		if (nullptr == pdrgpcrPart)
		{
			if (2 != pdrgpsymTarget->Size() || !implicit)
			{
				pcrsDeclared->Release();
				pexprDerived->Release();
				return nullptr;
			}
			// An undeclared target-only Filter dependency vector is metadata;
			// an explicit constructor failure must not take this fallback.
			// Derive it from the predicate just constructed. If the symbol is
			// consumed elsewhere it still has to be defined and resolved there.
			pcrsDeclared->Include(pexprDerived->DeriveUsedColumns());
			continue;
		}
		pcrsDeclared->Include(pdrgpcrPart);
	}
	const BOOL fDependenciesExact =
		pcrsDeclared->Equals(pexprDerived->DeriveUsedColumns());
	pcrsDeclared->Release();
	if (!fDependenciesExact)
	{
		pexprDerived->Release();
		return nullptr;
	}
	return pexprDerived;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprBuildFilter
//
//	@doc:
//		Build the target Filter with its selected binding semantics.
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprBuildFilter(const CDSLOp *pop,
								   const CDSLModel *pmodel) const
{
	if (!m_prule->FUsesTypedBindings())
		return PexprBuildLegacyFilter(pop, pmodel);
	CExpression *child = PexprBuild((*pop)[0], pmodel);
	CExpression *predicate = PexprBuildFilterPredicate(pop, pmodel);
	const BOOL correlated = 3 == pop->Pdrgpsym()->Size();
	const auto copy = m_input_col_maps.find((*pop)[0]);
	CExpression *scope = child;
	if (copy != m_input_col_maps.end())
		scope = pmodel->PexprTable(PsymResolve((*(*pop)[0]->Pdrgpsym())[0]));
	if (nullptr == child || nullptr == scope || nullptr == predicate ||
		!CDSLExprListUtils::FRowScalar(predicate) ||
		(!correlated &&
		 !scope->DeriveOutputColumns()->ContainsAll(
			 predicate->DeriveUsedColumns())))
	{
		CRefCount::SafeRelease(child);
		CRefCount::SafeRelease(predicate);
		return nullptr;
	}
	if (correlated)
	{
		// The union alone is insufficient: swapping local/outer vectors must
		// not silently change the scope in which an actual column is read.
		for (ULONG i = 1; i < 3; i++)
		{
			CColRefArray *declared = PdrgpcrResolveCols(
				PsymResolve((*pop->Pdrgpsym())[i]), pmodel);
			CColRefArray *actual = CDSLColumnDomain::PdrgpcrFilterDependencies(
				m_mp, pop, predicate, scope, i);
			// Dependency partitions are sets; AttrsUnion preserves construction
			// order, which need not be the column-id order of DeriveUsedColumns.
			CColRefSet *declaredSet = GPOS_NEW(m_mp) CColRefSet(m_mp);
			if (nullptr != declared) declaredSet->Include(declared);
			CColRefSet *actualSet = GPOS_NEW(m_mp) CColRefSet(m_mp, actual);
			const BOOL valid =
				nullptr != declared && declaredSet->Equals(actualSet);
			declaredSet->Release();
			actualSet->Release();
			actual->Release();
			if (!valid)
			{
				child->Release();
				predicate->Release();
				return nullptr;
			}
		}
	}
	if (copy != m_input_col_maps.end())
	{
		// Only this range's visible columns may be renamed in the enclosing filter.
		CAutoRef<UlongToColRefMap> ports(GPOS_NEW(m_mp) UlongToColRefMap(m_mp));
		CColRefSetIter used(*predicate->DeriveUsedColumns());
		while (used.Advance())
		{
			CColRef *col = used.Pcr();
			if (scope->DeriveOutputColumns()->FMember(col))
			{
				const ULONG id = col->Id();
				CColRef *live = copy->second->Find(&id);
				if (nullptr == live || !child->DeriveOutputColumns()->FMember(live))
				{
					child->Release();
					predicate->Release();
					return nullptr;
				}
				ports->Insert(GPOS_NEW(m_mp) ULONG(id), live);
			}
		}
		CExpression *mapped = PexprRemapPredicate(m_mp, predicate, ports.Value());
		predicate->Release();
		predicate = mapped;
	}
	// Preserve the proved target tree, including nested filters and NOTs.
	return GPOS_NEW(m_mp) CExpression(
		m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp), child, predicate);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprBuildUnion
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprBuildUnion(const CDSLOp *pop,
								  const CDSLModel *pmodel) const
{
	if (2 != pop->UlChildren() || nullptr == pop->Pdrgpsym() ||
		(0 != pop->Pdrgpsym()->Size() && 2 != pop->Pdrgpsym()->Size() &&
		 4 != pop->Pdrgpsym()->Size()))
	{
		return nullptr;
	}

	CExpression *pexprLeft = PexprBuild((*pop)[0], pmodel);
	CExpression *pexprRight = PexprBuild((*pop)[1], pmodel);
	if (nullptr == pexprLeft || nullptr == pexprRight)
	{
		CRefCount::SafeRelease(pexprLeft);
		CRefCount::SafeRelease(pexprRight);
		return nullptr;
	}

	CExpressionArray *pdrgpexprBindings = pmodel->PdrgpexprUnionBindings();
	CExpression *rgpexprTarget[2] = {pexprLeft, pexprRight};
	CExpression *grouped = nullptr;
	CColRefArray *declaredOutput = 2 <= pop->Pdrgpsym()->Size()
		? PdrgpcrResolveCols(PsymResolve((*pop->Pdrgpsym())[0]), pmodel) : nullptr;
	for (ULONG i = 0; declaredOutput && pdrgpexprBindings && i < pdrgpexprBindings->Size(); ++i)
	{
		auto *binding = (*pdrgpexprBindings)[i];
		const BOOL addsGrouping = pop->Eopid() == binding->Pop()->Eopid() &&
			2 == binding->Arity() && FAddsGrouping(binding, rgpexprTarget);
		if (!dslproperties::FCanNarrowDistinctUnion(m_mp, binding, declaredOutput) ||
			(addsGrouping && !FSetGroupingAllowed(pmodel, binding, declaredOutput)))
		{
			pexprLeft->Release();
			pexprRight->Release();
			return nullptr;
		}
		if (addsGrouping)
			grouped = binding;
	}

	CColRefArray *pdrgpcrOutput = nullptr;
	CColRefArray *rgpdrgpcrInput[2] = {nullptr, nullptr};
	BOOL swapped = false;
	BOOL fOwnsInputMappings = false;

	for (ULONG ulBinding = 0;
		 nullptr != pdrgpexprBindings && ulBinding < pdrgpexprBindings->Size();
		 ulBinding++)
	{
		CExpression *pexprSource = (*pdrgpexprBindings)[ulBinding];
		if (2 != pexprSource->Arity())
		{
			continue;
		}
		CLogicalSetOp *popSource =
			CLogicalSetOp::PopConvert(pexprSource->Pop());
		CColRefArray *pdrgpcrCandidateOutput = popSource->PdrgpcrOutput();
		CColRef2dArray *pdrgpdrgpcrCandidateInput =
			popSource->PdrgpdrgpcrInput();
		if (2 != pdrgpdrgpcrCandidateInput->Size() ||
			(0 == pdrgpcrCandidateOutput->Size() &&
			 (EdslopUnion != pop->Edslop() || 4 != pop->Pdrgpsym()->Size())))
		{
			continue;
		}
		if (2 <= pop->Pdrgpsym()->Size())
		{
			if (nullptr == declaredOutput || !CColRef::Equals(declaredOutput, pdrgpcrCandidateOutput))
			{
				continue;
			}
		}

		BOOL rgfFits[2][2];
		for (ULONG ulTarget = 0; ulTarget < 2; ulTarget++)
		{
			CColRefSet *pcrsTarget =
				rgpexprTarget[ulTarget]->DeriveOutputColumns();
			// Four-slot templates declare the positional input maps. Reuse a
			// source map only if it is the declared map, not merely available
			// in the target's unordered output set.
			CColRefArray *declared = 4 == pop->Pdrgpsym()->Size()
				? PdrgpcrResolveCols(PsymResolve((*pop->Pdrgpsym())[2 + ulTarget]), pmodel)
				: nullptr;
			CColRefArray *mapped = nullptr == declared ? nullptr
				: PdrgpcrMapToTarget((*pop)[ulTarget], rgpexprTarget[ulTarget], declared, pmodel);
			for (ULONG ulSource = 0; ulSource < 2; ulSource++)
			{
				CColRefArray *pdrgpcrInput =
					(*pdrgpdrgpcrCandidateInput)[ulSource];
				rgfFits[ulTarget][ulSource] =
					pdrgpcrInput->Size() == pdrgpcrCandidateOutput->Size() &&
					FColSetContainsArray(pcrsTarget, pdrgpcrInput) &&
					(4 != pop->Pdrgpsym()->Size() ||
					 (nullptr != mapped && CColRef::Equals(mapped, pdrgpcrInput)));
			}
			CRefCount::SafeRelease(mapped);
		}

		if (rgfFits[0][0] && rgfFits[1][1])
		{
			pdrgpcrOutput = pdrgpcrCandidateOutput;
			rgpdrgpcrInput[0] = (*pdrgpdrgpcrCandidateInput)[0];
			rgpdrgpcrInput[1] = (*pdrgpdrgpcrCandidateInput)[1];
			break;
		}
		if (rgfFits[0][1] && rgfFits[1][0])
		{
			pdrgpcrOutput = pdrgpcrCandidateOutput;
			// Keep the source maps until the swapped branches are built.
			rgpdrgpcrInput[0] = (*pdrgpdrgpcrCandidateInput)[0];
			rgpdrgpcrInput[1] = (*pdrgpdrgpcrCandidateInput)[1];
			swapped = true;
			break;
		}
	}

	// A target SetOp may be newly introduced rather than a reshaping of a
	// source SetOp (Join-over-Union distribution is the canonical example).
	// Its explicit full-row output binding supplies the stable output order;
	// derive each input array by following Input-copy and source-SetOp positional
	// correspondences through the already-built target branch.
	if (nullptr == pdrgpcrOutput && 2 <= pop->Pdrgpsym()->Size())
	{
		const CDSLSymbol *psymAttrs = PsymResolve((*pop->Pdrgpsym())[0]);
		const CDSLSymbol *psymSchema = PsymResolve((*pop->Pdrgpsym())[1]);
		CColRefArray *pdrgpcrAttrs =
			PdrgpcrResolveCols(psymAttrs, pmodel);
		CColRefArray *pdrgpcrSchema =
			PdrgpcrResolveCols(psymSchema, pmodel);
		if (nullptr != pdrgpcrAttrs && nullptr != pdrgpcrSchema &&
			CColRef::Equals(pdrgpcrAttrs, pdrgpcrSchema))
		{
			CColRefArray *pdrgpcrLeftAttrs = 4 == pop->Pdrgpsym()->Size()
				? PdrgpcrResolveCols(PsymResolve((*pop->Pdrgpsym())[2]), pmodel)
				: pdrgpcrAttrs;
			CColRefArray *pdrgpcrRightAttrs = 4 == pop->Pdrgpsym()->Size()
				? PdrgpcrResolveCols(PsymResolve((*pop->Pdrgpsym())[3]), pmodel)
				: pdrgpcrAttrs;
			rgpdrgpcrInput[0] = nullptr == pdrgpcrLeftAttrs
				? nullptr
				: PdrgpcrMapToTarget((*pop)[0], pexprLeft,
								 pdrgpcrLeftAttrs, pmodel);
			rgpdrgpcrInput[1] = nullptr == pdrgpcrRightAttrs
				? nullptr
				: PdrgpcrMapToTarget((*pop)[1], pexprRight,
								 pdrgpcrRightAttrs, pmodel);
			BOOL valid = nullptr != rgpdrgpcrInput[0] && nullptr != rgpdrgpcrInput[1];
			BOOL freshen_right = false;
			for (ULONG child = 0; valid && child < 2; ++child)
			{
				valid = rgpdrgpcrInput[child]->Size() == pdrgpcrAttrs->Size();
				for (ULONG col = 0; valid && col < pdrgpcrAttrs->Size(); ++col)
				{
					CColRef *input = (*rgpdrgpcrInput[child])[col];
					CColRef *output = (*pdrgpcrAttrs)[col];
					valid = input->RetrieveType()->MDId()->Equals(output->RetrieveType()->MDId()) &&
						input->TypeModifier() == output->TypeModifier();
					for (ULONG i = 0; valid && child == 1 && i < pdrgpcrAttrs->Size(); ++i)
						freshen_right |= input == (*pdrgpcrAttrs)[i];
				}
			}
			const BOOL aliasAggregate = valid && freshen_right && FContainsGbAgg(pexprRight);
			// A source SetOp with overlapping input identities may map them to different
			// positions. An alias on its rebuilt branch cannot resolve that ambiguity.
			if (aliasAggregate && nullptr != pdrgpexprBindings && 0 != pdrgpexprBindings->Size())
				valid = false;
			if (valid)
			{
				// Explicit projections can restore the same schema in both
				// branches; ORCA requires fresh identities in non-first inputs.
				if (freshen_right)
				{
					CColRefArray *fresh = aliasAggregate
						? PdrgpcrAliasSetOpChild(m_mp, pexprRight, rgpdrgpcrInput[1])
						: PdrgpcrFreshenSetOpChild(pop, pexprRight, rgpdrgpcrInput[1]);
					rgpexprTarget[1] = pexprRight;
					rgpdrgpcrInput[1]->Release();
					rgpdrgpcrInput[1] = fresh;
				}
				pdrgpcrOutput = pdrgpcrAttrs;
				fOwnsInputMappings = true;
			}
			else
			{
				CRefCount::SafeRelease(rgpdrgpcrInput[0]);
				CRefCount::SafeRelease(rgpdrgpcrInput[1]);
			}
		}
	}

	if (nullptr == pdrgpcrOutput)
	{
		pexprLeft->Release();
		pexprRight->Release();
		return nullptr;
	}

	// The optional Union output symbols describe the complete ordered set-op
	// row.  Do not silently accept a target declaration that resolves to some
	// other columns: that would make the textual rule stronger than the
	// instantiated expression.  Legacy Union(...) rules have no such contract.
	if (2 <= pop->Pdrgpsym()->Size())
	{
		const CDSLSymbol *psymAttrs = PsymResolve((*pop->Pdrgpsym())[0]);
		const CDSLSymbol *psymSchema = PsymResolve((*pop->Pdrgpsym())[1]);
		CColRefArray *pdrgpcrAttrs =
			PdrgpcrResolveCols(psymAttrs, pmodel);
		CColRefArray *pdrgpcrSchema =
			PdrgpcrResolveCols(psymSchema, pmodel);
		if (nullptr == pdrgpcrAttrs || nullptr == pdrgpcrSchema ||
			!CColRef::Equals(pdrgpcrAttrs, pdrgpcrOutput) ||
			!CColRef::Equals(pdrgpcrSchema, pdrgpcrOutput))
		{
			pexprLeft->Release();
			pexprRight->Release();
			return nullptr;
		}
	}

	if (swapped)
	{
		// The first branch names the result. Bind by position: a single input
		// column can supply several outputs, even when their identities differ.
		CColRefArray *first = rgpdrgpcrInput[1];
		BOOL valid = !FContainsGbAgg(pexprRight) && !CUtils::FHasDuplicates(pdrgpcrOutput);
		const CColRefSet *defined = pexprLeft->DeriveOutputColumns();
		for (ULONG i = 0; valid && i < first->Size(); ++i)
		{
			CColRef *from = (*first)[i];
			CColRef *to = (*pdrgpcrOutput)[i];
			valid = !defined->FMember(to) &&
				from->RetrieveType()->MDId()->Equals(to->RetrieveType()->MDId()) &&
				from->TypeModifier() == to->TypeModifier();
		}
		if (!valid)
		{
			pexprLeft->Release();
			pexprRight->Release();
			return nullptr;
		}
		CExpressionArray *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
		for (ULONG i = 0; i < first->Size(); ++i)
		{
			items->Append(CUtils::PexprScalarProjectElement(m_mp, (*pdrgpcrOutput)[i],
				CUtils::PexprScalarIdent(m_mp, (*first)[i])));
		}
		rgpexprTarget[0] = CUtils::PexprLogicalProject(m_mp, pexprLeft,
			GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), items), false);

		rgpdrgpcrInput[1] = PdrgpcrFreshenSetOpChild(
			pop, rgpexprTarget[1], rgpdrgpcrInput[0]);
		rgpdrgpcrInput[0] = pdrgpcrOutput;
		pdrgpcrOutput->AddRef();
		fOwnsInputMappings = true;
	}

	pdrgpcrOutput->AddRef();
	CColRef2dArray *pdrgpdrgpcrInput =
		GPOS_NEW(m_mp) CColRef2dArray(m_mp);
	CExpressionArray *pdrgpexprChildren =
		GPOS_NEW(m_mp) CExpressionArray(m_mp);
	for (ULONG ul = 0; ul < 2; ul++)
	{
		CExpression *pexprChild = rgpexprTarget[ul];
		// The explicit input map hides aggregate outputs that a standalone
		// DISTINCT would have to project away. Keep the original computation.
		if (!swapped && nullptr != grouped && pexprChild != (*grouped)[ul] &&
			FGroupedOn(pexprChild, rgpdrgpcrInput[ul]) &&
			FGroupedOn((*grouped)[ul], rgpdrgpcrInput[ul]))
		{
			CExpression *input = (*grouped)[ul];
			input->AddRef();
			pexprChild->Release();
			pexprChild = input;
		}
		// UNION ALL contributes its arms in order under either kind of UNION.
		// A captured suffix retains the original maps before its binary-view aliases.
		CExpression *source = pmodel->PexprNaryUnionSource(pexprChild);
		const ULONG first = nullptr == source ? 0 : 1;
		if (nullptr == source && EdslopUnion == (*pop)[ul]->Edslop() &&
			!(*pop)[ul]->FDistinct())
			source = pexprChild;
		if (EdslopUnion == pop->Edslop() && nullptr != source &&
			COperator::EopLogicalUnionAll == pexprChild->Pop()->Eopid())
		{
			auto *popChild = CLogicalSetOp::PopConvert(pexprChild->Pop());
			auto *pdrgpdrgpcrChild =
				CLogicalSetOp::PopConvert(source->Pop())->PdrgpdrgpcrInput();
			if (CColRef::Equals(popChild->PdrgpcrOutput(), rgpdrgpcrInput[ul]) &&
				source->Arity() == pdrgpdrgpcrChild->Size() && first < source->Arity() &&
				(ul != 0 || CColRef::Equals(pdrgpcrOutput, (*pdrgpdrgpcrChild)[first])))
			{
				for (ULONG ulChild = first; ulChild < source->Arity(); ++ulChild)
				{
					CColRefArray *pdrgpcrChild =
						(*pdrgpdrgpcrChild)[ulChild];
					pdrgpcrChild->AddRef();
					pdrgpdrgpcrInput->Append(pdrgpcrChild);
					(*source)[ulChild]->AddRef();
					pdrgpexprChildren->Append((*source)[ulChild]);
				}
				if (fOwnsInputMappings)
				{
					rgpdrgpcrInput[ul]->Release();
				}
				pexprChild->Release();
				continue;
			}
		}
		if (!fOwnsInputMappings)
		{
			rgpdrgpcrInput[ul]->AddRef();
		}
		pdrgpdrgpcrInput->Append(rgpdrgpcrInput[ul]);
		pdrgpexprChildren->Append(pexprChild);
	}

	COperator *popSet = nullptr;
	if (EdslopUnion == pop->Edslop())
		popSet = pop->FDistinct()
			? static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalUnion(
				  m_mp, pdrgpcrOutput, pdrgpdrgpcrInput))
			: static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalUnionAll(
				  m_mp, pdrgpcrOutput, pdrgpdrgpcrInput));
	else if (EdslopIntersect == pop->Edslop())
		popSet = pop->FDistinct()
			? static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalIntersect(
				  m_mp, pdrgpcrOutput, pdrgpdrgpcrInput))
			: static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalIntersectAll(
				  m_mp, pdrgpcrOutput, pdrgpdrgpcrInput));
	else if (EdslopExcept == pop->Edslop())
		popSet = pop->FDistinct()
			? static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalDifference(
				  m_mp, pdrgpcrOutput, pdrgpdrgpcrInput))
			: static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalDifferenceAll(
				  m_mp, pdrgpcrOutput, pdrgpdrgpcrInput));
	else
	{
		pdrgpcrOutput->Release();
		pdrgpdrgpcrInput->Release();
		pdrgpexprChildren->Release();
		return nullptr;
	}
	return GPOS_NEW(m_mp) CExpression(m_mp, popSet, pdrgpexprChildren);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PosBuildSort
//---------------------------------------------------------------------------
COrderSpec *
CDSLInstantiator::PosBuildSort(const CDSLOp *pop,
							   const CDSLModel *pmodel,
							   CExpression *pexprChild) const
{
	GPOS_ASSERT(nullptr != pop);
	GPOS_ASSERT(EdslopSort == pop->Edslop());
	if (nullptr == pop->Pdrgpsym() || 1 != pop->Pdrgpsym()->Size())
	{
		return nullptr;
	}
	const CDSLSymbol *symbol = PsymResolve((*pop->Pdrgpsym())[0]);
	if (EdslsortSpec == pop->Edslsort())
	{
		if (EdslsymOrder != symbol->Esymkind())
			return nullptr;
		COrderSpecArray *orders = pmodel->PdrgposOrder(symbol);
		if (nullptr == orders || 1 != orders->Size())
			return nullptr;
		COrderSpec *pos = (*orders)[0];
		CColRefSet *output = pexprChild->DeriveOutputColumns();
		CColRefSet *required = pos->PcrsUsed(m_mp);
		const BOOL valid = output->ContainsAll(required);
		required->Release();
		if (!valid)
			return nullptr;
		pos->AddRef();
		return pos;
	}
	if (EdslsortAsc != pop->Edslsort() &&
		EdslsortDesc != pop->Edslsort())
		return nullptr;

	CColRefArray *pdrgpcr = PdrgpcrResolveCols(symbol, pmodel);
	if (nullptr == pdrgpcr || 0 == pdrgpcr->Size())
	{
		return nullptr;
	}

	CColRefSet *pcrsOutput = pexprChild->DeriveOutputColumns();
	for (ULONG ul = 0; ul < pdrgpcr->Size(); ul++)
	{
		if (!pcrsOutput->FMember((*pdrgpcr)[ul]))
		{
			return nullptr;
		}
	}

	const IMDType::ECmpType ecmpt =
		(EdslsortAsc == pop->Edslsort()) ? IMDType::EcmptL
										 : IMDType::EcmptG;
	const COrderSpec::ENullTreatment ent =
		(EdslsortAsc == pop->Edslsort()) ? COrderSpec::EntLast
										 : COrderSpec::EntFirst;
	COrderSpec *pos = GPOS_NEW(m_mp) COrderSpec(m_mp);
	for (ULONG ul = 0; ul < pdrgpcr->Size(); ul++)
	{
		CColRef *pcr = (*pdrgpcr)[ul];
		IMDId *pmdid = pcr->RetrieveType()->GetMdidForCmpType(ecmpt);
		if (!IMDId::IsValid(pmdid))
		{
			pos->Release();
			return nullptr;
		}
		pmdid->AddRef();
		pos->Append(pmdid, pcr, ent);
	}
	return pos;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprBuildSort
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprBuildSort(const CDSLOp *pop,
								 const CDSLModel *pmodel) const
{
	if (1 != pop->UlChildren())
	{
		return nullptr;
	}
	CExpression *pexprChild = PexprBuild((*pop)[0], pmodel);
	if (nullptr == pexprChild)
	{
		return nullptr;
	}
	COrderSpec *pos = PosBuildSort(pop, pmodel, pexprChild);
	if (nullptr == pos)
	{
		pexprChild->Release();
		return nullptr;
	}

	return GPOS_NEW(m_mp) CExpression(
		m_mp,
		GPOS_NEW(m_mp) CLogicalLimit(m_mp, pos, true /*global*/,
									 false /*has count*/, false /*top DML*/),
		pexprChild, CUtils::PexprScalarConstInt8(m_mp, 0),
		CUtils::PexprScalarConstInt8(m_mp, 0, true /*is null*/));
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprBuildLimit
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprBuildLimit(const CDSLOp *pop,
								  const CDSLModel *pmodel) const
{
	if (1 != pop->UlChildren() || nullptr == pop->Pdrgpsym() ||
		2 != pop->Pdrgpsym()->Size())
	{
		return nullptr;
	}

	CExpression *pexprCount =
		PexprResolveScalar((*pop->Pdrgpsym())[0], pmodel);
	CExpression *pexprOffset =
		PexprResolveScalar((*pop->Pdrgpsym())[1], pmodel);
	if (nullptr == pexprCount || nullptr == pexprOffset)
	{
		CRefCount::SafeRelease(pexprCount);
		CRefCount::SafeRelease(pexprOffset);
		return nullptr;
	}

	const CDSLOp *popChild = (*pop)[0];
	const CDSLOp *popSort = nullptr;
	CExpression *pexprChild = nullptr;
	if (EdslopSort == popChild->Edslop())
	{
		popSort = popChild;
		if (1 != popSort->UlChildren())
		{
			return nullptr;
		}
		pexprChild = PexprBuild((*popSort)[0], pmodel);
	}
	else
	{
		pexprChild = PexprBuild(popChild, pmodel);
	}
	if (nullptr == pexprChild)
	{
		pexprCount->Release();
		pexprOffset->Release();
		return nullptr;
	}

	// Reapplying a rule must not grow a chain of identical unordered fetches.
	// Keep OFFSET, order, DML and non-constant bounds observable.
	LINT count, offset;
	if (!popSort && COperator::EopLogicalLimit == pexprChild->Pop()->Eopid() &&
		3 == pexprChild->Arity() &&
		dslproperties::FNonnegativeLimitBound(pexprCount, &count) && count > 0 &&
		dslproperties::FNonnegativeLimitBound(pexprOffset, &offset) && offset == 0 &&
		pexprCount->Matches((*pexprChild)[2]) && pexprOffset->Matches((*pexprChild)[1]))
	{
		const auto *inner = CLogicalLimit::PopConvert(pexprChild->Pop());
		if (inner->FGlobal() && inner->FHasCount() && inner->Pos()->IsEmpty() &&
			!inner->IsTopLimitUnderDMLorCTAS())
		{
			pexprCount->Release();
			pexprOffset->Release();
			return pexprChild;
		}
	}

	COrderSpec *pos = nullptr;
	if (nullptr != popSort)
	{
		pos = PosBuildSort(popSort, pmodel, pexprChild);
	}
	else
	{
		pos = GPOS_NEW(m_mp) COrderSpec(m_mp);
	}
	if (nullptr == pos)
	{
		pexprChild->Release();
		pexprCount->Release();
		pexprOffset->Release();
		return nullptr;
	}

	return GPOS_NEW(m_mp) CExpression(
		m_mp,
		GPOS_NEW(m_mp) CLogicalLimit(m_mp, pos, true /*global*/,
									 !FNullScalarConst(pexprCount),
									 false /*top DML*/),
		pexprChild, pexprOffset, pexprCount);
}

CExpression *
CDSLInstantiator::PexprBuildWindow(const CDSLOp *pop,
								   const CDSLModel *pmodel) const
{
	const BOOL fFrame = EdslopWindowFrame == pop->Edslop();
	if ((!fFrame && EdslopWindowRows != pop->Edslop()) ||
		1 != pop->UlChildren() || nullptr == pop->Pdrgpsym() ||
		(fFrame ? 4 : 3) != pop->Pdrgpsym()->Size())
	{
		return nullptr;
	}

	const ULONG ulWindow = fFrame ? 3 : 2;
	const CDSLSymbol *psymWindow =
		PsymResolve((*pop->Pdrgpsym())[ulWindow]);
	CAutoRef<CExpression> projectList(PexprResolveWindow(psymWindow, pmodel));
	CExpression *pexprProjectList = projectList.Value();
	const CDSLSymbol *psymCarrier = psymWindow;
	const auto *binding = nullptr == m_prule ? nullptr : m_prule->Pexprdefs()->Pdef(psymWindow);
	if (nullptr != binding &&
		binding->Binding() == CDSLExpressionDefinitions::EBuild &&
		binding->Edslexpr() == EdslexprContext)
	{
		// Context changes one occurrence, not the window's partition/order/frame
		// carrier. Typed aliases must resolve to that same captured window.
		psymCarrier = m_prule->Pexprdefs()->PsymRefRoot(binding->PsymOperand(0));
	}
	CExpression *pexprCarrier = pmodel->PexprWindowCarrier(psymCarrier);
	for (ULONG ulDepth = 0;
		 nullptr == pexprCarrier && nullptr != m_prule &&
		 ulDepth < m_prule->Pexprdefs()->UlDefinitions(); ulDepth++)
	{
		const CDSLSymbol *psymPredecessor = nullptr;
		for (ULONG ul = 0; ul < m_prule->Pexprdefs()->UlDefinitions(); ul++)
		{
			const CDSLExpressionDefinitions::CDefinition *pdef =
				m_prule->Pexprdefs()->PdefAt(ul);
			if (0 < pdef->Arity() && pdef->PsymOperand(0) == psymCarrier)
			{
				psymPredecessor = pdef->PsymOutput();
				break;
			}
		}
		if (nullptr == psymPredecessor ||
			EdslsymWindow != psymPredecessor->Esymkind())
		{
			break;
		}
		psymCarrier = psymPredecessor;
		pexprCarrier = pmodel->PexprWindowCarrier(psymCarrier);
	}
	if (nullptr == pexprCarrier ||
		nullptr == pexprProjectList ||
		COperator::EopLogicalSequenceProject !=
			pexprCarrier->Pop()->Eopid() ||
		2 != pexprCarrier->Arity())
	{
		return nullptr;
	}

	CLogicalSequenceProject *popSource =
		CLogicalSequenceProject::PopConvert(pexprCarrier->Pop());
	if (fFrame != popSource->FHasFrameSpecs())
	{
		return nullptr;
	}
	// The carrier preserves opaque window functions and their spec indexes.
	// Reuse it only if it implements the metadata requested by the target.
	CColRefArray *partition = PdrgpcrResolveCols((*pop->Pdrgpsym())[0], pmodel);
	COrderSpecArray *orders = pmodel->PdrgposOrder(PsymResolve((*pop->Pdrgpsym())[1]));
	CWindowFrameArray *frames = fFrame
		? pmodel->PdrgpwfFrame(PsymResolve((*pop->Pdrgpsym())[2])) : popSource->Pdrgpwf();
	if (nullptr == partition || nullptr == orders || nullptr == frames ||
		!COrderSpec::Equals(orders, popSource->Pdrgpos()) ||
		!CWindowFrame::Equals(frames, popSource->Pdrgpwf()))
	{
		return nullptr;
	}
	if (CDistributionSpec::EdtHashed == popSource->Pds()->Edt())
	{
		const auto *keys = CDistributionSpecHashed::PdsConvert(popSource->Pds())->Pdrgpexpr();
		if (partition->Size() != keys->Size()) return nullptr;
		for (ULONG i = 0; i < keys->Size(); ++i)
		{
			if (COperator::EopScalarIdent != (*keys)[i]->Pop()->Eopid() ||
				(*partition)[i] != CScalarIdent::PopConvert((*keys)[i]->Pop())->Pcr())
				return nullptr;
		}
	}
	else if (CDistributionSpec::EdtSingleton != popSource->Pds()->Edt() ||
			 0 != partition->Size())
	{
		return nullptr;
	}
	CExpression *pexprChild = PexprBuild((*pop)[0], pmodel);
	if (nullptr == pexprChild)
	{
		return nullptr;
	}

	// Reusing an opaque window shell is valid only while every input column it
	// references remains available. A future operator that remaps columns must
	// provide an explicit remapping contract instead of silently producing a
	// dangling SequenceProject.
	if (!FWindowColumns(popSource, pexprChild, pexprProjectList))
	{
		pexprChild->Release();
		return nullptr;
	}

	popSource->Pds()->AddRef();
	popSource->Pdrgpos()->AddRef();
	popSource->Pdrgpwf()->AddRef();
	pexprProjectList->AddRef();
	return CUtils::PexprLogicalSequenceProject(
		m_mp, popSource->Pspt(), popSource->Pds(), popSource->Pdrgpos(),
		popSource->Pdrgpwf(), pexprChild, pexprProjectList);
}

CExpression *
CDSLInstantiator::PexprBuildRowNumber(const CDSLOp *pop,
									  const CDSLModel *pmodel) const
{
	if (EdslopRowNumber != pop->Edslop() || 1 != pop->UlChildren() ||
		nullptr == pop->Pdrgpsym() || 3 != pop->Pdrgpsym()->Size())
	{
		return nullptr;
	}
	CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
	CColRefArray *pdrgpcrPartition =
		PdrgpcrResolveCols((*pdrgpsym)[0], pmodel);
	COrderSpecArray *pdrgpos =
		pmodel->PdrgposOrder(PsymResolve((*pdrgpsym)[1]));
	CColRefArray *pdrgpcrRank =
		pmodel->PdrgpcrRank(PsymResolve((*pdrgpsym)[2]));
	if (nullptr == pdrgpcrPartition || nullptr == pdrgpos ||
		nullptr == pdrgpcrRank || 1 != pdrgpcrRank->Size())
	{
		return nullptr;
	}
	CExpression *pexprChild = PexprBuild((*pop)[0], pmodel);
	if (nullptr == pexprChild || !CDSLConstraintChecker(m_mp).FRankInputAllowed(
			m_prule, (*pdrgpsym)[2], pexprChild, pdrgpcrPartition))
	{
		CRefCount::SafeRelease(pexprChild);
		return nullptr;
	}
	CExpression *pexpr = CXformUtils::PexprWindowWithRowNumber(
		m_mp, pexprChild, pdrgpcrPartition, (*pdrgpcrRank)[0], pdrgpos);
	pexprChild->Release();
	const CExpression *item = (*(*pexpr)[1])[0];
	if (!CDSLExprListUtils::FTypedProjectElement(item) ||
		(*pdrgpcrRank)[0]->TypeModifier() != CScalar::PopConvert((*item)[0]->Pop())->TypeModifier() ||
		!FWindowColumns(CLogicalSequenceProject::PopConvert(pexpr->Pop()),
						(*pexpr)[0], (*pexpr)[1]))
	{
		pexpr->Release();
		return nullptr;
	}
	return pexpr;
}

CExpression *
CDSLInstantiator::PexprBuildAssertMaxOneRow(const CDSLOp *pop,
										const CDSLModel *pmodel) const
{
	if (EdslopAssertMaxOneRow != pop->Edslop() ||
		1 != pop->UlChildren() || nullptr == pop->Pdrgpsym() ||
		0 != pop->Pdrgpsym()->Size())
	{
		return nullptr;
	}
	CExpression *pexprChild = PexprBuild((*pop)[0], pmodel);
	if (nullptr == pexprChild)
	{
		return nullptr;
	}
	CExpression *pexprAssert =
		CXformUtils::PexprAssertOneRow(m_mp, pexprChild);
	pexprChild->Release();
	return pexprAssert;
}
