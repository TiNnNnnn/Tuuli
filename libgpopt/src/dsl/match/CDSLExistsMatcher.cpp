//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLExistsMatcher.cpp
//---------------------------------------------------------------------------
#include "CDSLExistsMatcher.h"
#include "CDSLJoinPredicate.h"

#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApply.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubqueryNotExists.h"
#include "naucrates/base/IDatumInt2.h"
#include "naucrates/base/IDatumInt4.h"
#include "naucrates/base/IDatumInt8.h"

using namespace gpopt;
using namespace gpnaucrates;

namespace
{
BOOL
FScalarConstIntOne(CExpression *pexpr)
{
	if (COperator::EopScalarConst != pexpr->Pop()->Eopid())
	{
		return false;
	}

	IDatum *pdatum = CScalarConst::PopConvert(pexpr->Pop())->GetDatum();
	if (pdatum->IsNull())
	{
		return false;
	}

	switch (pdatum->GetDatumType())
	{
		case IMDType::EtiInt2:
			return 1 == dynamic_cast<IDatumInt2 *>(pdatum)->Value();
		case IMDType::EtiInt4:
			return 1 == dynamic_cast<IDatumInt4 *>(pdatum)->Value();
		case IMDType::EtiInt8:
			return 1 == dynamic_cast<IDatumInt8 *>(pdatum)->Value();
		default:
			return false;
	}
}

BOOL
FDirectExistential(CExpression *pexpr, BOOL fNegated)
{
	const COperator::EOperatorId eopidExpected =
		fNegated ? COperator::EopScalarSubqueryNotExists
				 : COperator::EopScalarSubqueryExists;
	return eopidExpected == pexpr->Pop()->Eopid() && 1 == pexpr->Arity();
}
}  // namespace

BOOL
CDSLExistsMatcher::FExistsLimitOne(CExpression *pexpr) const
{
	if (COperator::EopLogicalLimit != pexpr->Pop()->Eopid() ||
		3 != pexpr->Arity())
	{
		return false;
	}

	CLogicalLimit *popLimit = CLogicalLimit::PopConvert(pexpr->Pop());
	return popLimit->FGlobal() && popLimit->FHasCount() &&
		   CUtils::FHasZeroOffset(pexpr) && FScalarConstIntOne((*pexpr)[2]);
}

BOOL
CDSLExistsMatcher::FMatch(const CDSLOp *pop, CExpression *pexpr,
						  CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != pop);
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != pmodel);
	GPOS_ASSERT(EdslopExists == pop->Edslop() ||
				EdslopNotExists == pop->Edslop());
	const BOOL fNegated = EdslopNotExists == pop->Edslop();

	CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
	const ULONG ulSymbols = nullptr == pdrgpsym ? 0 : pdrgpsym->Size();
	if (2 != pop->UlChildren() || nullptr == pdrgpsym ||
		(0 != ulSymbols && 3 != ulSymbols))
	{
		return false;
	}

	// Typed bindings preserve the scalar subquery's demand, including on the
	// exact native existential carrier checked below. Do not split conjuncts.
	const CDSLRule *rule = m_pmatcher->Prule();
	if (nullptr != rule && rule->FUsesTypedBindings())
	{
		if (COperator::EopLogicalSelect == pexpr->Pop()->Eopid())
			return 0 == ulSymbols && 2 == pexpr->Arity() &&
				FDirectExistential((*pexpr)[1], fNegated) &&
				m_pmatcher->FMatch((*pop)[0], (*pexpr)[0], pmodel) &&
				m_pmatcher->FMatch((*pop)[1], (*(*pexpr)[1])[0], pmodel);
	}

	// The predicate-bearing form is the common view of a decorrelated
	// semi-join whose condition has no extractable equality key. Equality-plus-
	// residual conditions use InSubFilter<a a p a a>; keeping the shapes
	// disjoint prevents two different DSL operators from claiming the same
	// expression. Keep this domain for both reference syntaxes: changing target
	// aliases must not turn a predicate-only source into a full SemiJoin pattern.
	// SemiJoin<p a a> is available for rules that need the complete ON domain.
	if (3 == ulSymbols)
	{
		if (fNegated ||
			COperator::EopLogicalLeftSemiJoin != pexpr->Pop()->Eopid() ||
			3 != pexpr->Arity() ||
			0 != pexpr->DeriveOuterReferences()->Size() ||
			(nullptr != rule && rule->FUsesTypedBindings() &&
			 !CDSLExprListUtils::FRowScalar((*pexpr)[2])))
		{
			return false;
		}

		CAutoRef<CColRefArray> lhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
		CAutoRef<CColRefArray> rhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
		CAutoRef<CExpressionArray> rest(GPOS_NEW(m_mp) CExpressionArray(m_mp));
		if (!CDSLMatchView::FSplitJoinPredicate((*pexpr)[2], (*pexpr)[0],
				lhs.Value(), rhs.Value(), rest.Value()) || lhs->Size() || !rest->Size())
			return false;

		CAutoRef<CExpression> pred(CPredicateUtils::PexprConjunction(m_mp, rest.Reset()));
		dslmatch::SJoinPredicate on(m_mp, (*pexpr)[0], (*pexpr)[1], pred.Value());
		return on.exact && m_pmatcher->FMatch((*pop)[0], (*pexpr)[0], pmodel) &&
			m_pmatcher->FMatch((*pop)[1], (*pexpr)[1], pmodel) &&
			on.FBind(m_pmatcher, pmodel, *pdrgpsym, 0);
	}

	// Before native subquery unnesting, EXISTS is represented as
	// Select(outer, ScalarSubqueryExists(inner)). Matching this shape is what
	// lets the DSL rule replace CXformSelect2Apply instead of depending on it.
	if (COperator::EopLogicalSelect == pexpr->Pop()->Eopid())
	{
		if (2 != pexpr->Arity())
		{
			return false;
		}

		// EXISTS frequently arrives with translator-generated guards, e.g.
		// NOT(outer_agg IS NULL) AND EXISTS(...). Consume exactly one direct
		// existential conjunct and bind all other conjuncts with its outer input.
		CExpressionArray *pdrgpexprConj =
			CPredicateUtils::PdrgpexprConjuncts(m_mp, (*pexpr)[1]);
		CExpression *pexprExists = nullptr;
		for (ULONG ul = 0; ul < pdrgpexprConj->Size(); ul++)
		{
			CExpression *pexprConj = (*pdrgpexprConj)[ul];
			if (nullptr == pexprExists &&
				FDirectExistential(pexprConj, fNegated))
			{
				pexprExists = pexprConj;
			}
		}

		BOOL fMatched = false;
		if (nullptr != pexprExists)
		{
			CExpressionArray *pdrgpexprResidual =
				GPOS_NEW(m_mp) CExpressionArray(m_mp);
			for (ULONG ul = 0; ul < pdrgpexprConj->Size(); ul++)
			{
				CExpression *pexprConj = (*pdrgpexprConj)[ul];
				if (pexprConj != pexprExists)
				{
					pexprConj->AddRef();
					pdrgpexprResidual->Append(pexprConj);
				}
			}
			(*pexpr)[0]->AddRef();
			CExpression *pexprOuter = CUtils::PexprSafeSelect(
				m_mp, (*pexpr)[0],
				CPredicateUtils::PexprConjunction(m_mp, pdrgpexprResidual));
			fMatched = m_pmatcher->FMatch((*pop)[0], pexprOuter, pmodel) &&
				m_pmatcher->FMatch((*pop)[1], (*pexprExists)[0], pmodel);
			pexprOuter->Release();
		}
		pdrgpexprConj->Release();
		return fMatched;
	}

	// Keep accepting the post-unnesting representation as well. This allows
	// rules to participate regardless of whether another exploration path has
	// already introduced the Apply. LIMIT 1 is the native implementation detail
	// used for an uncorrelated EXISTS and is transparent to the DSL.
	const COperator::EOperatorId eopidApply =
		fNegated ? COperator::EopLogicalLeftAntiSemiApply
				 : COperator::EopLogicalLeftSemiApply;
	const COperator::EOperatorId eopidOrigin =
		fNegated ? COperator::EopScalarSubqueryNotExists
				 : COperator::EopScalarSubqueryExists;
	if (eopidApply == pexpr->Pop()->Eopid())
	{
		if (3 != pexpr->Arity() ||
			!CUtils::FScalarConstTrue((*pexpr)[2]))
		{
			return false;
		}

		CLogicalApply *popApply = dynamic_cast<CLogicalApply *>(pexpr->Pop());
		if (nullptr == popApply || eopidOrigin != popApply->EopidOriginSubq())
		{
			return false;
		}

		CExpression *pexprInner = (*pexpr)[1];
		if (!fNegated && FExistsLimitOne(pexprInner))
		{
			pexprInner = (*pexprInner)[0];
		}

		return m_pmatcher->FMatch((*pop)[0], (*pexpr)[0], pmodel) &&
			   m_pmatcher->FMatch((*pop)[1], pexprInner, pmodel);
	}

	return false;
}

// EOF
