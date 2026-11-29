// Construct native predicates from the rule's bound symbols and expression definitions.
#include "gpopt/dsl/CDSLInstantiator.h"

#include "../CDSLInstantiatorUtils.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CScalarBoolOp.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarSubqueryAll.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/operators/CScalarSubqueryExists.h"

using namespace gpopt;

CExpression *
dslinstantiator::PexprBooleanConnective(CMemoryPool *mp, CExpression *left,
	CExpression *right, BOOL conjunction)
{
	const auto neutral = conjunction ? CUtils::FScalarConstTrue : CUtils::FScalarConstFalse;
	const auto absorbing = conjunction ? CUtils::FScalarConstFalse : CUtils::FScalarConstTrue;
	if (neutral(left))
	{
		left->Release();
		return right;
	}
	// Keep an open operand even beside an absorbing constant: it can raise an error.
	if (neutral(right) || (absorbing(left) && absorbing(right)))
	{
		right->Release();
		return left;
	}
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp,
		conjunction ? CScalarBoolOp::EboolopAnd : CScalarBoolOp::EboolopOr), left, right);
}

CExpression *
dslinstantiator::PexprBuildNegation(CMemoryPool *mp, CExpression *input, BOOL fNotTrue)
{
	GPOS_ASSERT(nullptr != input);
	if (fNotTrue)
	{
		return GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBooleanTest(mp, CScalarBooleanTest::EbtIsNotTrue),
			input);
	}
	// The native constructor preserves its operand, even for constants or NOT.
	return CUtils::PexprNegate(mp, input);
}

CExpression *
CDSLInstantiator::PexprResolvePredicate(const CDSLSymbol *psym,
									   const CDSLModel *pmodel,
									   ULONG ulDepth) const
{
	if (nullptr == psym || nullptr == m_prule ||
		EdslsymPred != psym->Esymkind() ||
		ulDepth > UlBindingDepthLimit())
	{
		return nullptr;
	}
	psym = PsymResolve(psym);
	CExpression *pexprBound = pmodel->PexprPred(psym);
	if (nullptr == pexprBound)
	{
		pexprBound = m_phmDerivedPreds->Find(psym);
		if (nullptr != pexprBound && !CDSLMatchView::FBooleanValue(pexprBound))
			return nullptr;
	}
	if (nullptr != pexprBound)
	{
		pexprBound->AddRef();
		return pexprBound;
	}

	const CDSLExpressionDefinitions::CDefinition *pdef =
		m_prule->Pexprdefs()->Pdef(psym);
	if (nullptr != pdef &&
		CDSLExpressionDefinitions::ELegacy != pdef->Binding())
	{
		// A source pattern is a test/capture, never a recipe for
		// manufacturing a missing source value. Only target definitions may
		// construct values.
		if (CDSLExpressionDefinitions::EBuild != pdef->Binding())
		{
			return nullptr;
		}
		if (EdslexprContext == pdef->Edslexpr())
			return PexprResolveContext(psym, pmodel, ulDepth);
		if (EdslexprExists == pdef->Edslexpr())
		{
			CExpression *query = pmodel->PexprTable(PsymResolve(pdef->PsymOperand(0)));
			if (nullptr == query || !query->Pop()->FLogical()) return nullptr;
			query->AddRef();
			return GPOS_NEW(m_mp) CExpression(m_mp,
				GPOS_NEW(m_mp) CScalarSubqueryExists(m_mp), query);
		}
		if (EdslexprAny == pdef->Edslexpr() || EdslexprAll == pdef->Edslexpr())
		{
			CExpression *head = static_cast<CExpression *>(pmodel->PvalLookup(PsymResolve(pdef->PsymOperand(0))));
			CExpression *query = pmodel->PexprTable(PsymResolve(pdef->PsymOperand(3)));
			CColRefArray *outputs = PdrgpcrResolveCols(pdef->PsymOperand(2), pmodel, ulDepth + 1);
			if (nullptr == outputs || 1 != outputs->Size()) return nullptr;
			const CColRef *output = (*outputs)[0];
			CExpressionArray *arguments = PdrgpexprResolveArguments(pdef->PsymOperand(1), pmodel, ulDepth + 1);
			// Every c capture is a native binary comparison, independent of the
			// quantifier and selected column specified by this target template.
			if (nullptr == head || COperator::EopScalarCmp != head->Pop()->Eopid() ||
				!CDSLMatchView::FQuantifiedInputs(head, query, arguments, output))
			{
				CRefCount::SafeRelease(arguments);
				return nullptr;
			}
			const auto *comparison = CScalarCmp::PopConvert(head->Pop());
			IMDId *id = comparison->MdIdOp();
			id->AddRef();
			auto *name = GPOS_NEW(m_mp) CWStringConst(m_mp, comparison->Pstr()->GetBuffer());
			COperator *op = EdslexprAny == pdef->Edslexpr()
				? static_cast<COperator *>(GPOS_NEW(m_mp) CScalarSubqueryAny(m_mp, id, name, output))
				: static_cast<COperator *>(GPOS_NEW(m_mp) CScalarSubqueryAll(m_mp, id, name, output));
			query->AddRef();
			(*arguments)[0]->AddRef();
			CExpression *result = GPOS_NEW(m_mp) CExpression(m_mp, op, query, (*arguments)[0]);
			arguments->Release();
			return result;
		}
		if (EdslexprCompare == pdef->Edslexpr())
		{
			CExpression *head = static_cast<CExpression *>(pmodel->PvalLookup(PsymResolve(pdef->PsymOperand(0))));
			CExpressionArray *arguments = PdrgpexprResolveArguments(pdef->PsymOperand(1), pmodel, ulDepth + 1);
			if (nullptr == head || nullptr == arguments || 2 != arguments->Size())
			{
				CRefCount::SafeRelease(arguments);
				return nullptr;
			}
			if (COperator::EopScalarCmp != head->Pop()->Eopid() ||
				!CPredicateUtils::FBuiltInComparisonIsVeryStrict(
					CScalarCmp::PopConvert(head->Pop())->MdIdOp()) ||
				!CDSLMatchView::FScalarCall(head) ||
				!CDSLMatchView::FCallArgumentTypes(head, arguments))
			{
				arguments->Release();
				return nullptr;
			}
			head->Pop()->AddRef();
			CExpression *result = GPOS_NEW(m_mp) CExpression(m_mp, head->Pop(), arguments);
			if (!CDSLMatchView::FScalarCall(result)) { result->Release(); return nullptr; }
			return result;
		}

		if (EdslexprValueBool == pdef->Edslexpr())
		{
			CExpression *value = PexprResolveScalar(pdef->PsymOperand(0), pmodel, ulDepth + 1);
			if (nullptr != value && IMDType::EtiBool !=
				COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(
					CScalar::PopConvert(value->Pop())->MdidType())->GetDatumType())
			{
				value->Release();
				return nullptr;
			}
			// Boolean value and predicate share the same native scalar; no cast.
			return value;
		}
	}
	else
	{
		const CDSLConstraint *split = nullptr;
		const auto *constraints = m_prule->Pdrgpcon();
		for (ULONG i = 0; i < constraints->Size(); ++i)
		{
			const auto *con = (*constraints)[i];
			const auto *ports = con->Pdrgpsym();
			if (con->Edslcon() != EdslconPredicateDomainSplit || ports->Size() != 9 ||
				((*ports)[1] != psym && (*ports)[2] != psym))
				continue;
			if (nullptr != split || nullptr != pdef) return nullptr;
			split = con;
		}
		if (nullptr != split)
		{
			if (!FMaterializePredicateDomainSplit(split, pmodel, ulDepth))
				return nullptr;
			CExpression *value = m_phmDerivedPreds->Find(psym);
			if (nullptr != value) value->AddRef();
			return value;
		}
		if (nullptr == pdef) return nullptr;
	}
	const auto kind = pdef->Edslexpr();
	switch (kind)
	{
		case EdslexprNullSafeEq:
		{
			CColRefArray *left = PdrgpcrResolveCols(pdef->PsymOperand(0), pmodel, ulDepth + 1);
			CColRefArray *right = PdrgpcrResolveCols(pdef->PsymOperand(1), pmodel, ulDepth + 1);
			if (!CDSLMatchView::FNullSafeEqComparableColumns(left, right)) return nullptr;
			return CPredicateUtils::PexprINDFConjunction(m_mp, left, right);
		}
		case EdslexprRef:
			return PexprResolvePredicate(pdef->PsymOperand(0), pmodel, ulDepth + 1);
		case EdslexprNot:
		case EdslexprNotTrue:
		{
			CExpression *input = PexprResolvePredicate(pdef->PsymOperand(0), pmodel, ulDepth + 1);
			return nullptr == input ? nullptr :
				dslinstantiator::PexprBuildNegation(m_mp, input, kind == EdslexprNotTrue);
		}
		case EdslexprAnd:
		case EdslexprOr:
		{
			CExpression *left = PexprResolvePredicate(pdef->PsymOperand(0), pmodel, ulDepth + 1);
			if (nullptr == left) return nullptr;
			CExpression *right = PexprResolvePredicate(pdef->PsymOperand(1), pmodel, ulDepth + 1);
			if (nullptr == right)
			{
				left->Release();
				return nullptr;
			}
			return dslinstantiator::PexprBooleanConnective(m_mp, left, right, kind == EdslexprAnd);
		}
		default:
			return nullptr;
	}
}
