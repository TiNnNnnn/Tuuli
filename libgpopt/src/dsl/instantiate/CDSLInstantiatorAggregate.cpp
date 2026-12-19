// Grouping, aggregate outputs and HAVING over the rebuilt input.
#include "gpopt/dsl/CDSLInstantiator.h"

#include "CDSLInstantiatorUtils.h"
#include "../ir/CDSLAggSymbols.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarProjectList.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{
// A minimal key is valid only for the original input and complete grouping
// vector. Reuse stage and duplicate flags only when the scalar list also matches.
CLogicalGbAgg *
PopTargetAggregate(CMemoryPool *mp, CExpression *source, CColRefArray *keys,
                   CExpression *child, CExpression *list)
{
	CLogicalGbAgg *original = nullptr;
	if (source && COperator::EopLogicalGbAgg == source->Pop()->Eopid())
		original = CLogicalGbAgg::PopConvert(source->Pop());

	if (original && CColRef::Equals(original->Pdrgpcr(), keys) &&
		((*source)[0] == child || (*source)[0]->Matches(child)))
	{
		if ((*source)[1]->Matches(list))
		{
			original->AddRef();
			return original;
		}
		if (auto *minimal = original->PdrgpcrMinimal())
		{
			keys->AddRef();
			minimal->AddRef();
			return GPOS_NEW(mp) CLogicalGbAgg(mp, keys, minimal, COperator::EgbaggtypeGlobal);
		}
	}
	keys->AddRef();
	return GPOS_NEW(mp) CLogicalGbAgg(mp, keys, COperator::EgbaggtypeGlobal);
}

BOOL
FMatchesAggregateSchema(CMemoryPool *mp, const CColRefArray *keys,
                        const CColRefArray *outputs, const CColRefArray *schema,
                        const CColRefSet *expected, BOOL typed)
{
	// Repeated identities and overlap between keys and outputs are invalid.
	if (expected->Size() != keys->Size() + outputs->Size()) return false;
	if (!typed)
	{
		CAutoRef<CColRefSet> declared(GPOS_NEW(mp) CColRefSet(mp, schema));
		return expected->Equals(declared.Value());
	}
	// Typed schemas expose keys followed by aggregate items, in order.
	if (schema->Size() != expected->Size()) return false;
	ULONG pos = 0;
	for (const auto *part : {keys, outputs})
		for (ULONG i = 0; i < part->Size(); ++i)
			if ((*schema)[pos++] != (*part)[i]) return false;
	return true;
}
}  // namespace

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
	CAutoRef<CColRefSet> schema(GPOS_NEW(m_mp) CColRefSet(m_mp, pdrgpcrGroup));
	CAutoRef<CColRefArray> inferredOutputs;
	CColRefArray *pdrgpcrAggOutputs;
	if (nullptr == symbols.outputs)
	{
		inferredOutputs = CUtils::PdrgpcrExcludeColumns(m_mp, pdrgpcrSchema, schema.Value());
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

	schema->Include(pdrgpcrAggOutputs);
	if (!FMatchesAggregateSchema(m_mp, pdrgpcrGroup, pdrgpcrAggOutputs,
			pdrgpcrSchema, schema.Value(), m_prule->FUsesTypedBindings()))
		return nullptr;

	CAutoRef<CColRefSet> used(GPOS_NEW(m_mp) CColRefSet(m_mp));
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
			return nullptr;
		}
		used->Include(pexprFunc->DeriveUsedColumns());
	}
	CAutoRef<CColRefSet> declared(GPOS_NEW(m_mp) CColRefSet(m_mp, pdrgpcrAggInputs));
	if (!used->Equals(declared.Value())) return nullptr;

	CAutoRef<CExpression> child(PexprBuild((*pop)[0], pmodel));
	CExpression *pexprChild = child.Value();
	if (nullptr == pexprChild) return nullptr;
	CColRefSet *pcrsChild = pexprChild->DeriveOutputColumns();

	// A second occurrence of Input has fresh column identities. Only use
	// its recorded range-variable map, after validating the declared program.
	const auto copy = m_input_col_maps.find((*pop)[0]);
	CAutoRef<CColRefArray> liveGroup;
	CAutoRef<CExpressionArray> liveFunctions;
	CAutoRef<UlongToColRefMap> groupMap;
	CExpression *pexprSourceAgg = pmodel->PexprAggBinding(psymSchema);
	const BOOL groupAvailable = FColSetContainsArray(pcrsChild, pdrgpcrGroup);
	BOOL fColumnsValid = groupAvailable && pcrsChild->ContainsAll(used.Value());
	if (!fColumnsValid && pop == m_prule->PfragTgt()->PopRoot() &&
		nullptr != pexprSourceAgg && (*pexprSourceAgg)[0] == pexprChild &&
		groupAvailable)
	{
		// At the matched scope, the original input and its ambient parameters
		// keep their identities. A missing local column cannot become a parameter.
		used->Exclude(pcrsChild);
		const auto *outer = pmodel->PcrsSourceOuter();
		fColumnsValid = nullptr != outer && outer->ContainsAll(used.Value()) &&
			(*pexprSourceAgg)[1]->DeriveUsedColumns()->ContainsAll(used.Value());
	}
	if (!fColumnsValid && copy != m_input_col_maps.end())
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
				fColumnsValid = !schema->FMember(to);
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
	if (!fColumnsValid) return nullptr;

	CExpressionArray *pdrgpexprPrEl =
		GPOS_NEW(m_mp) CExpressionArray(m_mp);
	for (ULONG ul = 0; ul < pdrgpexprFuncs->Size(); ul++)
	{
		CExpression *pexprFunc = (*pdrgpexprFuncs)[ul];
		pexprFunc->AddRef();
		pdrgpexprPrEl->Append(CUtils::PexprScalarProjectElement(
			m_mp, (*pdrgpcrAggOutputs)[ul], pexprFunc));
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
				return nullptr;
			}
			break;
		}
	}

	auto *op = PopTargetAggregate(m_mp, pexprSourceAgg, pdrgpcrGroup, pexprChild, pexprAggList);
	CExpression *pexprResult = GPOS_NEW(m_mp) CExpression(m_mp, op, child.Reset(), pexprAggList);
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
