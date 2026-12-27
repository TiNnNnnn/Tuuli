// Resolve column captures, typed references, metadata and fresh Bind outputs.
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/operators/CScalarSubquery.h"

using namespace gpopt;

CColRefArray *
CDSLInstantiator::PdrgpcrCacheColumns(const CDSLSymbol *psym, CColRefArray *columns) const
{
	return columns && m_derived_columns.Insert(m_mp, psym, columns) ? columns : nullptr;
}

CColRefArray *
CDSLInstantiator::PdrgpcrResolveCols(const CDSLSymbol *psym,
									const CDSLModel *pmodel,
									ULONG ulDepth, BOOL *implicit) const
{
	if (nullptr != implicit) *implicit = false;
	if (nullptr == psym || nullptr == m_prule ||
		ulDepth > UlBindingDepthLimit())
	{
		return nullptr;
	}
	psym = PsymResolve(psym);
	// Relational domains retain physical row-identity columns; OutputAttrs
	// separately selects the observable output vector.
	if (EdslsymTable == psym->Esymkind())
	{
		auto *cached = m_derived_columns.Find(psym);
		if (nullptr != cached) return cached;
		CExpression *input = pmodel->PexprTable(psym);
		if (nullptr == input) return nullptr;
		CColRefArray *columns = input->DeriveOutputColumns()->Pdrgpcr(m_mp);
		return PdrgpcrCacheColumns(psym, columns);
	}
	if (EdslsymAttrs != psym->Esymkind() &&
		EdslsymSchema != psym->Esymkind())
	{
		return nullptr;
	}

	CRefCount *pval = pmodel->PvalLookup(psym);
	if (nullptr != pval)
	{
		return dynamic_cast<CColRefArray *>(pval);
	}
	if (auto *cached = m_derived_columns.Find(psym)) return cached;
	const auto *binding = m_prule->Pexprdefs()->Pdef(psym);
	if (nullptr != binding && CDSLExpressionDefinitions::ELegacy != binding->Binding())
	{
		if (CDSLExpressionDefinitions::EBuild != binding->Binding())
			return nullptr;
		if (EdslexprRef == binding->Edslexpr())
			return PdrgpcrResolveCols(binding->PsymOperand(0), pmodel, ulDepth + 1);
		if (EdslexprScalarDeps == binding->Edslexpr())
		{
			const CDSLSymbol *input = binding->PsymOperand(0);
			CExpression *pexpr = EdslsymExpr == input->Esymkind()
				? PexprResolveExpr(input, pmodel, ulDepth + 1)
				: EdslsymPred == input->Esymkind()
					? PexprResolvePredicate(input, pmodel, ulDepth + 1)
					: PexprResolveScalar(input, pmodel, ulDepth + 1);
			if (nullptr == pexpr) return nullptr;
			CColRefArray *columns = pexpr->DeriveUsedColumns()->Pdrgpcr(m_mp);
			pexpr->Release();
			return PdrgpcrCacheColumns(psym, columns);
		}
		return nullptr;
	}

	const auto source = m_prule->BindingSource(psym);
	if (source.invalid) return nullptr;
	if (source.definition)
		return PdrgpcrFromColumnConstraint(source.definition, psym, pmodel, ulDepth);
	if (source.rankOutput || nullptr != binding)
		return m_prule->Pexprdefs()->FHasLegacyEqualities()
			? PdrgpcrFromLegacyEquality(psym, pmodel, ulDepth) : nullptr;
	const auto *producer = source.bind;
	if (nullptr != producer)
	{
		CExpression *value = PexprResolveScalar((*producer->Pdrgpsym())[0], pmodel, ulDepth + 1);
		if (nullptr == value) return nullptr;
		CColRef *column = nullptr;
		if (COperator::EopScalarSubquery == value->Pop()->Eopid())
			column = const_cast<CColRef *>(CScalarSubquery::PopConvert(value->Pop())->Pcr());
		else if (COperator::EopScalarSubqueryExists == value->Pop()->Eopid() ||
				 COperator::EopScalarSubqueryNotExists == value->Pop()->Eopid() ||
				 COperator::EopScalarSubqueryAny == value->Pop()->Eopid() ||
				 COperator::EopScalarSubqueryAll == value->Pop()->Eopid())
			column = pmodel->PcrCreateSubqueryResult(producer, value);
		value->Release();
		if (nullptr == column) return nullptr;
		auto *columns = GPOS_NEW(m_mp) CColRefArray(m_mp);
		columns->Append(column);
		return PdrgpcrCacheColumns(psym, columns);
	}
	if (m_prule->Pexprdefs()->FHasLegacyEqualities())
		return PdrgpcrFromLegacyEquality(psym, pmodel, ulDepth, implicit);
	if (nullptr != implicit) *implicit = EdslsideTarget == psym->Eside();
	return nullptr;
}

CColRefArray *
CDSLInstantiator::PdrgpcrFromColumnConstraint(const CDSLConstraint *pconDef,
	const CDSLSymbol *psym, const CDSLModel *pmodel, ULONG ulDepth) const
{
	if (EdslconAttrsEmpty == pconDef->Edslcon())
		return PdrgpcrCacheColumns(psym, GPOS_NEW(m_mp) CColRefArray(m_mp));
	if (EdslconExprNulls == pconDef->Edslcon())
	{
		CExpression *pexprNulls = PexprResolveExpr(
			(*pconDef->Pdrgpsym())[0], pmodel, ulDepth + 1);
		CRefCount::SafeRelease(pexprNulls);
		return m_derived_columns.Find(psym);
	}
	if (EdslconPredicateDomainSplit == pconDef->Edslcon())
	{
		if (!FMaterializePredicateDomainSplit(pconDef, pmodel, ulDepth))
		{
			return nullptr;
		}
		return m_derived_columns.Find(psym);
	}
	if (EdslconKeyAttrs == pconDef->Edslcon())
	{
		const auto *table = PsymResolve((*pconDef->Pdrgpsym())[1]);
		return PdrgpcrCacheColumns(psym, CDSLColumnDomain::PdrgpcrKey(m_mp, pmodel->PexprTable(table)));
	}
	if (EdslconOutputAttrs == pconDef->Edslcon())
	{
		const CDSLSymbol *psymTable =
			PsymResolve((*pconDef->Pdrgpsym())[1]);
		CColRefArray *pdrgpcrResult = nullptr;
		if (EdslsymExpr == psymTable->Esymkind())
		{
			CExpression *list = PexprResolveExpr(psymTable, pmodel, ulDepth + 1);
			pdrgpcrResult = CDSLExprListUtils::PdrgpcrOutput(m_mp, list);
			CRefCount::SafeRelease(list);
		}
		else if (EdslsymTable == psymTable->Esymkind())
		{
			CExpression *pexprTable = pmodel->PexprTable(psymTable);
			// OutputAttrs uses the same observable row domain as its checker.
			// List outputs instead retain their exact order.
			if (nullptr != pexprTable)
				pdrgpcrResult = pexprTable->DeriveOutputColumns()->Pdrgpcr(m_mp, true /*observable_only*/);
		}
		return PdrgpcrCacheColumns(psym, pdrgpcrResult);
	}
	if (EdslconSchemaFromAttrs == pconDef->Edslcon())
	{
		const CDSLSymbol *psymAttrs =
			PsymResolve((*pconDef->Pdrgpsym())[1]);
		if (EdslsymAttrs != psymAttrs->Esymkind())
		{
			return nullptr;
		}
		CColRefArray *pdrgpcrAttrs =
			PdrgpcrResolveCols(psymAttrs, pmodel, ulDepth + 1);
		if (nullptr == pdrgpcrAttrs)
		{
			return nullptr;
		}
		pdrgpcrAttrs->AddRef();
		return PdrgpcrCacheColumns(psym, pdrgpcrAttrs);
	}
	if (EdslconFuncAttrs == pconDef->Edslcon())
	{
		const CDSLSymbol *psymFuncs =
			PsymResolve((*pconDef->Pdrgpsym())[1]);
		CAutoRef<CExpressionArray> functions(PdrgpexprResolveFunctions(psymFuncs, pmodel));
		CExpressionArray *pdrgpexprFuncs = functions.Value();
		if (nullptr == pdrgpexprFuncs)
		{
			return nullptr;
		}
		CColRefSet *pcrsAttrs = GPOS_NEW(m_mp) CColRefSet(m_mp);
		for (ULONG ul = 0; ul < pdrgpexprFuncs->Size(); ul++)
		{
			pcrsAttrs->Include((*pdrgpexprFuncs)[ul]->DeriveUsedColumns());
		}
		CColRefArray *pdrgpcrAttrs = pcrsAttrs->Pdrgpcr(m_mp);
		pcrsAttrs->Release();
		return PdrgpcrCacheColumns(psym, pdrgpcrAttrs);
	}
	const auto kind = pconDef->Edslcon();
	if (EdslconAttrsUnion != kind && EdslconSchemaUnion != kind && EdslconAttrsIntersect != kind)
		return nullptr;

	const auto *symbols = pconDef->Pdrgpsym();
	const auto *left = (*symbols)[1];
	const auto *right = PsymResolve((*symbols)[2]);
	CAutoRef<CColRefArray> result;
	auto append = [&](CColRef *column) {
		result->Append(column);
		return true;
	};
	if (EdslconAttrsIntersect == kind)
	{
		if (left->Esymkind() != psym->Esymkind() && EdslsymTable != left->Esymkind())
			return nullptr;
		auto *input = PdrgpcrResolveCols(left, pmodel, ulDepth + 1);
		if (!input) return nullptr;
		CRefCount *binding = nullptr;
		if (EdslsymTable == right->Esymkind())
			binding = pmodel->PexprTable(right);
		else if (EdslsymAttrs == right->Esymkind() || EdslsymSchema == right->Esymkind())
			binding = PdrgpcrResolveCols(right, pmodel, ulDepth + 1);
		CAutoRef<CColRefSet> domain(CDSLColumnDomain::PcrsBinding(m_mp, binding));
		if (!domain.Value()) return nullptr;
		result = GPOS_NEW(m_mp) CColRefArray(m_mp);
		CDSLColumnDomain::FVisitIntersect(input, domain.Value(), append);
	}
	else
	{
		left = PsymResolve(left);
		if (!CDSLConstraintKindTable::FUnionSignature(kind, psym->Esymkind(),
				left->Esymkind(), right->Esymkind()))
			return nullptr;
		auto *first = PdrgpcrResolveCols(left, pmodel, ulDepth + 1);
		auto *second = PdrgpcrResolveCols(right, pmodel, ulDepth + 1);
		if (!first || !second) return nullptr;
		result = GPOS_NEW(m_mp) CColRefArray(m_mp);
		CDSLColumnDomain::FVisitUnion(m_mp, first, second, append);
	}
	return PdrgpcrCacheColumns(psym, result.Reset());
}
