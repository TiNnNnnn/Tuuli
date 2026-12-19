//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLInstantiatorBindings.cpp
// Alias resolution and typed expression construction. Only absent/legacy definitions
// reach the explicit compatibility resolvers; a failed typed construction never falls back.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLInstantiator.h"
#include "CDSLInstantiatorUtils.h"

#include "gpopt/base/CColRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CScalarIf.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubquery.h"

using namespace gpopt;

ULONG
CDSLInstantiator::UlBindingDepthLimit() const
{
	// Dependencies can cross between an expression definition and a constraint output.
	return m_prule->Pexprdefs()->UlDefinitions() + m_prule->Pdrgpcon()->Size();
}

const CDSLSymbol *
CDSLInstantiator::PsymResolve(const CDSLSymbol *psym) const
{
	return m_prule ? m_prule->PsymBindingOrigin(psym) : psym;
}

CExpressionArray *
CDSLInstantiator::PdrgpexprResolveArguments(const CDSLSymbol *symbol,
	const CDSLModel *model, ULONG depth) const
{
	GPOS_CHECK_STACK_SIZE;
	if (nullptr == m_prule || EdslsymValueList != symbol->Esymkind() ||
		depth > UlBindingDepthLimit()) return nullptr;
	symbol = PsymResolve(symbol);
	auto *bound = static_cast<CExpressionArray *>(model->PvalLookup(symbol));
	if (nullptr != bound)
	{
		for (ULONG i = 0; i < bound->Size(); ++i)
			if (!CDSLMatchView::FScalarValue((*bound)[i])) return nullptr;
		bound->AddRef();
		return bound;
	}
	const auto *def = m_prule->Pexprdefs()->Pdef(symbol);
	if (nullptr == def || CDSLExpressionDefinitions::EBuild != def->Binding()) return nullptr;
	if (EdslexprRef == def->Edslexpr())
		return PdrgpexprResolveArguments(def->PsymOperand(0), model, depth + 1);
	if (EdslexprArgs != def->Edslexpr()) return nullptr;
	CExpressionArray *arguments = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	if (0 == def->Arity()) return arguments;
	CExpression *value = PexprResolveScalar(def->PsymOperand(0), model, depth + 1);
	CExpressionArray *tail = PdrgpexprResolveArguments(def->PsymOperand(1), model, depth + 1);
	if (nullptr == value || nullptr == tail)
	{
		CRefCount::SafeRelease(value);
		CRefCount::SafeRelease(tail);
		arguments->Release();
		return nullptr;
	}
	arguments->Append(value);
	for (ULONG i = 0; i < tail->Size(); ++i)
	{
		(*tail)[i]->AddRef();
		arguments->Append((*tail)[i]);
	}
	tail->Release();
	return arguments;
}

CExpression *
CDSLInstantiator::PexprResolveContext(const CDSLSymbol *symbol,
	const CDSLModel *model, ULONG depth) const
{
	const auto *binding = m_prule->Pexprdefs()->Pdef(symbol);
	const auto *origin = m_prule->Pexprdefs()->PsymRefRoot(binding->PsymOperand(0));
	const auto *context = model->PcontextScalar(origin);
	CExpression *replacement = PexprResolveScalar(binding->PsymOperand(1), model, depth + 1);
	CExpression *result = nullptr == context || nullptr == replacement ? nullptr :
		context->PexprPlug(m_mp, replacement);
	CRefCount::SafeRelease(replacement);
	return result;
}

CExpression *
CDSLInstantiator::PexprResolveScalar(const CDSLSymbol *psym,
									const CDSLModel *pmodel, ULONG depth) const
{
	if (nullptr == psym || EdslsymScalar != psym->Esymkind() ||
		(nullptr != m_prule && depth > UlBindingDepthLimit()))
	{
		return nullptr;
	}
	const CDSLSymbol *psymResolved = PsymResolve(psym);
	CExpression *pexpr = pmodel->PexprScalar(psymResolved);
	if (nullptr != pexpr)
	{
		if (nullptr != m_prule && m_prule->FUsesTypedBindings() &&
			!CDSLMatchView::FScalarValue(pexpr)) return nullptr;
		pexpr->AddRef();
		return pexpr;
	}
	if (nullptr == m_prule)
	{
		return nullptr;
	}
	const auto *binding = m_prule->Pexprdefs()->Pdef(psymResolved);
	if (nullptr != binding && CDSLExpressionDefinitions::ELegacy != binding->Binding())
	{
		if (CDSLExpressionDefinitions::EBuild != binding->Binding())
			return nullptr;
		if (EdslexprRef == binding->Edslexpr())
			return PexprResolveScalar(binding->PsymOperand(0), pmodel, depth + 1);
		if (EdslexprContext == binding->Edslexpr())
			return PexprResolveContext(psymResolved, pmodel, depth);
		if (EdslexprColumn == binding->Edslexpr())
		{
			const auto *columns = PdrgpcrResolveCols(binding->PsymOperand(0), pmodel, depth + 1);
			return nullptr != columns && 1 == columns->Size()
				? CUtils::PexprScalarIdent(m_mp, (*columns)[0]) : nullptr;
		}
		if (EdslexprScalarSubquery == binding->Edslexpr())
		{
			const auto *outputs = PdrgpcrResolveCols(binding->PsymOperand(0), pmodel, depth + 1);
			CExpression *query = pmodel->PexprTable(PsymResolve(binding->PsymOperand(1)));
			if (nullptr == outputs || 1 != outputs->Size() ||
				!CDSLMatchView::FSelectedSubqueryInput(query, (*outputs)[0])) return nullptr;
			query->AddRef();
			return GPOS_NEW(m_mp) CExpression(m_mp,
				GPOS_NEW(m_mp) CScalarSubquery(m_mp, (*outputs)[0], false, false), query);
		}
		if (EdslexprCall == binding->Edslexpr())
		{
			auto *head = static_cast<CExpression *>(pmodel->PvalLookup(PsymResolve(binding->PsymOperand(0))));
			CExpressionArray *arguments = PdrgpexprResolveArguments(binding->PsymOperand(1), pmodel, depth + 1);
			if (nullptr == head || !CDSLMatchView::FCallArgumentTypes(head, arguments))
			{
				CRefCount::SafeRelease(arguments);
				return nullptr;
			}
			head->Pop()->AddRef();
			CExpression *call = GPOS_NEW(m_mp) CExpression(m_mp, head->Pop(), arguments);
			if (!CDSLMatchView::FScalarCall(call)) { call->Release(); return nullptr; }
			return call;
		}
		if (EdslexprCase == binding->Edslexpr())
		{
			CExpression *condition = PexprResolvePredicate(binding->PsymOperand(0), pmodel, depth + 1);
			CExpression *yes = PexprResolveScalar(binding->PsymOperand(1), pmodel, depth + 1);
			CExpression *no = PexprResolveScalar(binding->PsymOperand(2), pmodel, depth + 1);
			if (nullptr == condition || nullptr == yes || nullptr == no ||
				IMDType::EtiBool != COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(
					CScalar::PopConvert(condition->Pop())->MdidType())->GetDatumType() ||
				!CScalar::PopConvert(yes->Pop())->MdidType()->Equals(CScalar::PopConvert(no->Pop())->MdidType()))
			{
				CRefCount::SafeRelease(condition);
				CRefCount::SafeRelease(yes);
				CRefCount::SafeRelease(no);
				return nullptr;
			}
			// Keep native CASE laziness; never lower the arms into eager calls.
			IMDId *type = CScalar::PopConvert(yes->Pop())->MdidType();
			type->AddRef();
			return GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarIf(m_mp, type), condition, yes, no);
		}
		if (EdslexprBoolValue != binding->Edslexpr())
			return nullptr;
		CExpression *value = PexprResolvePredicate(binding->PsymOperand(0), pmodel, depth + 1);
		if (nullptr != value && IMDType::EtiBool !=
			COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(
				CScalar::PopConvert(value->Pop())->MdidType())->GetDatumType())
		{
			value->Release();
			return nullptr;
		}
		return value;
	}

	for (ULONG i = 0; i < m_prule->Pdrgpcon()->Size(); i++)
	{
		const auto *constraint = (*m_prule->Pdrgpcon())[i];
		if (CDSLConstraintKindTable::FScalarLiteral(constraint->Edslcon()) &&
			(*constraint->Pdrgpsym())[0] == psymResolved)
			return CUtils::PexprScalarConstInt8(m_mp,
				EdslconScalarOne == constraint->Edslcon() ? 1 : 0);
	}
	return nullptr;
}

CExpression *
CDSLInstantiator::PexprResolveWindow(const CDSLSymbol *symbol,
	const CDSLModel *model) const
{
	symbol = PsymResolve(symbol);
	CExpression *value = model->PexprWindow(symbol);
	if (nullptr != value)
	{
		value->AddRef();
		return value;
	}
	const auto *binding = m_prule->Pexprdefs()->Pdef(symbol);
	return nullptr != binding && binding->Binding() == CDSLExpressionDefinitions::EBuild &&
		binding->Edslexpr() == EdslexprContext ? PexprResolveContext(symbol, model, 0) : nullptr;
}

CExpressionArray *
CDSLInstantiator::PdrgpexprResolveFunctions(const CDSLSymbol *symbol,
	const CDSLModel *model) const
{
	symbol = PsymResolve(symbol);
	CExpressionArray *value = model->PdrgpexprFunc(symbol);
	if (nullptr != value)
	{
		value->AddRef();
		return value;
	}
	const auto *binding = m_prule->Pexprdefs()->Pdef(symbol);
	if (nullptr == binding || binding->Binding() != CDSLExpressionDefinitions::EBuild ||
		binding->Edslexpr() != EdslexprContext) return nullptr;
	CExpression *list = PexprResolveContext(symbol, model, 0);
	CExpressionArray *functions = CDSLExprListUtils::PdrgpexprFunctions(m_mp, list);
	CRefCount::SafeRelease(list);
	return functions;
}

CExpression *
CDSLInstantiator::PexprInstantiateBinding(const CDSLRule *prule,
										  const CDSLSymbol *psym,
										  const CDSLModel *pmodel)
{
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pmodel);
	if (!psym || (m_prule && m_prule != prule)) return nullptr;
	m_prule = prule;
	switch (psym->Esymkind())
	{
		case EdslsymPred: return PexprResolvePredicate(psym, pmodel);
		case EdslsymScalar: return PexprResolveScalar(psym, pmodel);
		case EdslsymExpr: return PexprResolveExpr(psym, pmodel);
		case EdslsymWindow: return PexprResolveWindow(psym, pmodel);
		case EdslsymFunc:
		{
			const auto *binding = m_prule->Pexprdefs()->Pdef(PsymResolve(psym));
			return nullptr != binding && binding->Binding() == CDSLExpressionDefinitions::EBuild &&
				binding->Edslexpr() == EdslexprContext ? PexprResolveContext(PsymResolve(psym), pmodel, 0) : nullptr;
		}
		default: return nullptr;
	}
}

// The expression and every reference to its output columns share one allocation.
CExpression *
CDSLInstantiator::PexprBuildNulls(const CDSLSymbol *symbol, CColRefArray *columns,
								  const CDSLSymbol *outputAttrs) const
{
	if (nullptr == columns) return nullptr;
	CExpression *list = CDSLExprListUtils::PexprNulls(m_mp, columns);
	if (nullptr != outputAttrs && nullptr == PdrgpcrCacheColumns(
			outputAttrs, CDSLExprListUtils::PdrgpcrOutput(m_mp, list)))
	{
		list->Release();
		return nullptr;
	}
	if (!m_derived_expressions.Insert(m_mp, symbol, list)) return nullptr;
	list->AddRef();
	return list;
}

CExpression *
CDSLInstantiator::PexprResolveExpr(const CDSLSymbol *psym,
								   const CDSLModel *pmodel,
								   ULONG ulDepth, BOOL setList) const
{
	if (nullptr == psym || EdslsymExpr != psym->Esymkind() ||
		ulDepth > UlBindingDepthLimit())
	{
		return nullptr;
	}
	psym = PsymResolve(psym);
	CExpression *pexprBound = pmodel->PexprExpr(psym);
	if (nullptr == pexprBound)
		pexprBound = m_derived_expressions.Find(psym);
	if (nullptr != pexprBound)
	{
		pexprBound->AddRef();
		return pexprBound;
	}
	const auto *binding = m_prule->Pexprdefs()->Pdef(psym);
	if (nullptr != binding && CDSLExpressionDefinitions::ELegacy != binding->Binding())
	{
		if (CDSLExpressionDefinitions::EBuild != binding->Binding())
			return nullptr;
		if (EdslexprRef == binding->Edslexpr())
			return PexprResolveExpr(binding->PsymOperand(0), pmodel, ulDepth + 1, setList);
		if (EdslexprContext == binding->Edslexpr())
			return PexprResolveContext(psym, pmodel, ulDepth);
		if (EdslexprNulls == binding->Edslexpr())
		{
			return PexprBuildNulls(psym, PdrgpcrResolveCols(binding->PsymOperand(0), pmodel, ulDepth + 1));
		}
		if (EdslexprConcat == binding->Edslexpr())
		{
			CExpression *left = PexprResolveExpr(binding->PsymOperand(0), pmodel, ulDepth + 1, setList);
			CExpression *right = PexprResolveExpr(binding->PsymOperand(1), pmodel, ulDepth + 1, setList);
			CExpression *result = nullptr;
			if (setList && CDSLExprListUtils::FTypedProjectList(left) &&
				CDSLExprListUtils::FTypedProjectList(right))
			{
				// SRF siblings advance in positional order, including which error is seen first.
				auto *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
				for (const auto *list : {left, right})
					if (list->Arity()) CUtils::AddRefAppend(items, list->PdrgPexpr(), 0);
				result = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), items);
			}
			else if (CDSLExprListUtils::FComputeList(left) && CDSLExprListUtils::FComputeList(right))
				result = CDSLExprListUtils::PexprConcat(m_mp, left, right);
			CRefCount::SafeRelease(left);
			CRefCount::SafeRelease(right);
			return result;
		}
		if (EdslexprItem != binding->Edslexpr())
			return nullptr;
		if (0 == binding->Arity())
			return GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp));
		CExpression *value = PexprResolveScalar(binding->PsymOperand(0), pmodel);
		CColRefArray *output = PdrgpcrResolveCols(binding->PsymOperand(1), pmodel);
		CExpression *tail = PexprResolveExpr(binding->PsymOperand(2), pmodel, ulDepth + 1, setList);
		if (nullptr == value || nullptr == output || 1 != output->Size() ||
			nullptr == tail || COperator::EopScalarProjectList != tail->Pop()->Eopid() ||
			!(*output)[0]->RetrieveType()->MDId()->Equals(CScalar::PopConvert(value->Pop())->MdidType()) ||
			(*output)[0]->TypeModifier() != CDSLMatchView::ScalarValueTypeModifier(value))
		{
			CRefCount::SafeRelease(value);
			CRefCount::SafeRelease(tail);
			return nullptr;
		}
		CExpressionArray *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
		items->Append(GPOS_NEW(m_mp) CExpression(m_mp,
			GPOS_NEW(m_mp) CScalarProjectElement(m_mp, (*output)[0]), value));
		for (ULONG i = 0; i < tail->Arity(); ++i)
		{
			(*tail)[i]->AddRef();
			items->Append((*tail)[i]);
		}
		tail->Release();
		return GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), items);
	}

	return m_prule->Pexprdefs()->FHasLegacyLists()
		? PexprResolveLegacyExpr(psym, pmodel, ulDepth) : nullptr;
}
