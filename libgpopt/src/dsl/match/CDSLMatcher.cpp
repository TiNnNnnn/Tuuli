//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLMatcher.cpp
//
//	@doc:
//		Implementation of the generic recursive matcher (see CDSLMatcher.h).
//		Mirrors WeTune Match.matchOne's dispatch skeleton.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLMatcher.h"

#include "CDSLAggMatcher.h"
#include "CDSLExistsMatcher.h"
#include "CDSLInSubMatcher.h"
#include "CDSLJoinMatcher.h"
#include "CDSLProjMatcher.h"
#include "CDSLQuantifiedMatcher.h"
#include "CDSLUnionMatcher.h"

#include "gpopt/base/COptCtxt.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/operators/CLogicalCTEConsumer.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/xforms/CXformUtils.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatcher::FMatchInput
//
//	@doc:
//		Input<t> is an opaque relational placeholder: any logical operator
//		qualifies, but scalar and physical expressions are not table bindings.
//		We bind the single <t> symbol to
//		the whole pexpr subtree (FBind AddRefs it). Repeated source symbols
//		require the same complete tree and column identities, even when Memo
//		extraction allocated a new CExpression. The original capture is retained.
//---------------------------------------------------------------------------
BOOL
CDSLMatcher::FMatchInput(const CDSLOp *pop, CExpression *pexpr,
						 CDSLModel *pmodel) const
{
	GPOS_ASSERT(EdslopInput == pop->Edslop());
	if (!pexpr->Pop()->FLogical())
	{
		return false;
	}

	CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
	// Input declares exactly one table symbol <t> (validated at parse time).
	if (nullptr == pdrgpsym || 1 != pdrgpsym->Size())
	{
		return false;
	}

	const CDSLSymbol *psymTable = (*pdrgpsym)[0];
	CExpression *existing = pmodel->PexprTable(psymTable);
	return nullptr != existing
		? CDSLMatchView::FSameCapturedExpression(existing, pexpr)
		: pmodel->FBind(psymTable, pexpr);
}

BOOL
CDSLMatcher::FMatchEmpty(const CDSLOp *pop, CExpression *pexpr,
					 CDSLModel *pmodel) const
{
	GPOS_ASSERT(EdslopEmpty == pop->Edslop());
	CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
	if (nullptr == pdrgpsym || 1 != pdrgpsym->Size() ||
		COperator::EopLogicalConstTableGet != pexpr->Pop()->Eopid() ||
		0 != pexpr->Arity())
	{
		return false;
	}
	CLogicalConstTableGet *popConst =
		CLogicalConstTableGet::PopConvert(pexpr->Pop());
	return 0 == popConst->Pdrgpdrgpdatum()->Size() &&
		pmodel->FBind((*pdrgpsym)[0], pexpr);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatcher::FMatchChildren
//
//	@doc:
//		Match the DSL op's relational children positionally. Every ORCA logical
//		operator we map to lays out its relational inputs FIRST (indices
//		[0, UlChildren)) with scalar children (predicates, project lists) after;
//		the DSL op's UlChildren() is exactly that relational arity (WeTune
//		OpKind.numPredecessors). Scalar children are consumed by symbol binding,
//		not walked here.
//---------------------------------------------------------------------------
BOOL
CDSLMatcher::FMatchChildren(const CDSLOp *pop, CExpression *pexpr,
							CDSLModel *pmodel) const
{
	const ULONG ulChildren = pop->UlChildren();

	// the live expression must have at least as many children as the template
	// has relational children (it may have more: trailing scalar children).
	if (pexpr->Arity() < ulChildren)
	{
		return false;
	}

	for (ULONG ul = 0; ul < ulChildren; ul++)
	{
		if (!FMatch((*pop)[ul], (*pexpr)[ul], pmodel))
		{
			return false;
		}
	}
	return true;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLMatcher::FMatch
//
//	@doc:
//		Match one DSL op subtree against one live expression. Dispatch mirrors
//		WeTune Match.matchOne: Input is the opaque leaf; everything else is an
//		operator-identity gate followed by symbol binding + child recursion.
//---------------------------------------------------------------------------
BOOL
CDSLMatcher::FMatch(const CDSLOp *pop, CExpression *pexpr,
					CDSLModel *pmodel) const
{
	const ULONG ulDepth = m_ulMatchDepth++;
	const BOOL fMatched = FMatchInternal(pop, pexpr, pmodel);
	--m_ulMatchDepth;
	if (fMatched && 0 == ulDepth)
		pmodel->SetMatchedSource(pexpr);
	if (!fMatched && (!m_fHasFailure || ulDepth > m_ulFailureDepth))
	{
		m_fHasFailure = true;
		m_ulFailureDepth = ulDepth;
		m_edslopFailureExpected = pop->Edslop();
		m_szFailureActual = pexpr->Pop()->SzId();
	}
	return fMatched;
}

BOOL
CDSLMatcher::FMatchSource(CExpression *source, CDSLModel **model)
{
	const CDSLOp *root = m_prule->PfragSrc()->PopRoot();
	*model = GPOS_NEW(m_mp) CDSLModel(m_mp, source->Pgexpr());
	m_failedContextFilter = nullptr;
	if (FMatch(root, source, *model))
		return true;
	if (nullptr == m_failedContextFilter)
		return false;

	// Keep successful bindings in their original order. Retry the conflicting
	// Filter once, in a fresh model so failed captures and carriers cannot leak.
	CDSLMatcher retry(m_mp, m_prule);
	retry.m_inputFirstFilter = m_failedContextFilter;
	CDSLModel *alternative = GPOS_NEW(m_mp) CDSLModel(m_mp, source->Pgexpr());
	if (!retry.FMatch(root, source, alternative))
	{
		alternative->Release();
		return false;
	}
	(*model)->Release();
	*model = alternative;
	return true;
}

BOOL
CDSLMatcher::FMatchInternal(const CDSLOp *pop, CExpression *pexpr,
							CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != pop);
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != pmodel);

	// Input<t>: opaque subtree placeholder — bind and stop (no identity check,
	// no child recursion).
	if (EdslopInput == pop->Edslop())
	{
		return FMatchInput(pop, pexpr, pmodel);
	}
	if (EdslopEmpty == pop->Edslop())
	{
		return FMatchEmpty(pop, pexpr, pmodel);
	}
	if (EdslopCTEConsumer == pop->Edslop())
	{
		CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
		if (nullptr == pdrgpsym || 1 != pdrgpsym->Size() ||
			COperator::EopLogicalCTEConsumer != pexpr->Pop()->Eopid() ||
			0 != pexpr->Arity())
		{
			return false;
		}
		CLogicalCTEConsumer *popConsumer =
			CLogicalCTEConsumer::PopConvert(pexpr->Pop());
		const ULONG ulCTEId = popConsumer->UlCTEId();
		CCTEInfo *pcteinfo = COptCtxt::PoctxtFromTLS()->Pcteinfo();
		return (pcteinfo->FEnableInlining() ||
				1 == pcteinfo->UlConsumers(ulCTEId) ||
				pcteinfo->HasOuterReferences(ulCTEId)) &&
			CXformUtils::FInlinableCTE(ulCTEId) &&
			pmodel->FBind((*pdrgpsym)[0], popConsumer->PexprInlined());
	}
	if (EdslopCTEAnchor == pop->Edslop())
	{
		if (COperator::EopLogicalCTEAnchor != pexpr->Pop()->Eopid() ||
			1 != pexpr->Arity())
		{
			return false;
		}
		CLogicalCTEAnchor *popAnchor =
			CLogicalCTEAnchor::PopConvert(pexpr->Pop());
		CCTEInfo *pcteinfo = COptCtxt::PoctxtFromTLS()->Pcteinfo();
		const ULONG ulConsumers = pcteinfo->UlConsumers(popAnchor->Id());
		CGroupExpression *pgexprOrigin = pexpr->Pgexpr();
		if (0 == ulConsumers ||
			(!pcteinfo->FEnableInlining() && 1 != ulConsumers &&
			 0 == pexpr->DeriveOuterReferences()->Size()) ||
			!CXformUtils::FInlinableCTE(popAnchor->Id()) ||
			(!GPOS_FTRACE(EopttraceExpandFullJoin) &&
			 nullptr != pgexprOrigin &&
			 CXform::ExfExpandFullOuterJoin == pgexprOrigin->ExfidOrigin()))
		{
			return false;
		}
	}

	if (EdslopFilter == pop->Edslop())
		return FMatchFilter(pop, pexpr, pmodel);

	// Proj<a s>: bind the projected-column symbols against the live
	// CLogicalProject's project list, then recurse the relational child. Like
	// Filter, Proj carries scalar structure (the project list) that only
	// operator-specific code reads, so it does not go through generic child
	// recursion (see CDSLProjMatcher, doc M1).
	//
	// Proj* (deduplicated projection) has NO CLogicalProject counterpart in ORCA
	// — SELECT DISTINCT becomes a CLogicalGbAgg (empty agg list). So a DISTINCT
	// Proj uses the Agg compatibility matcher for legacy rules; new expression
	// bindings use the exact DISTINCT projection adapter instead.
	if (EdslopProj == pop->Edslop())
	{
		CDSLProjMatcher pm(m_mp, this);
		return pop->FDistinct() ? pm.FMatchDistinct(pop, pexpr, pmodel)
								: pm.FMatch(pop, pexpr, pmodel);
	}

	// Compute<e a s> names ORCA's actual ComputeScalar/LET node. It shares the
	// Project shell with Proj, but deliberately bypasses every Proj compatibility
	// view and captures the complete scalar project list under <e>.
	if (EdslopCompute == pop->Edslop() || EdslopProjectSet == pop->Edslop())
	{
		CDSLProjMatcher pm(m_mp, this);
		return pm.FMatchCompute(pop, pexpr, pmodel);
	}

	// Corpus Agg<a a f s p> and the six-symbol extension route to the Agg
	// matcher, including ORCA's Select-over-GbAgg representation of HAVING.
	if (EdslopAgg == pop->Edslop())
	{
		CDSLAggMatcher am(m_mp, this);
		return am.FMatch(pop, pexpr, pmodel);
	}

	// EXISTS in a filter context is normalized by ORCA into a LeftSemiApply.
	// Its uncorrelated inner LIMIT 1 is an implementation detail hidden from the
	// two-child DSL operator.
	if (EdslopExists == pop->Edslop() ||
		EdslopNotExists == pop->Edslop())
	{
		CDSLExistsMatcher em(m_mp, this);
		return em.FMatch(pop, pexpr, pmodel);
	}

	if (EdslopInSubFilter == pop->Edslop())
	{
		CDSLInSubMatcher ism(m_mp, this);
		return ism.FMatch(pop, pexpr, pmodel);
	}

	if (EdslopAny == pop->Edslop() || EdslopAll == pop->Edslop())
	{
		CDSLQuantifiedMatcher qm(m_mp, this);
		return qm.FMatch(pop, pexpr, pmodel);
	}

	if (EdslopUnion == pop->Edslop() || EdslopIntersect == pop->Edslop() ||
		EdslopExcept == pop->Edslop())
	{
		CDSLUnionMatcher um(m_mp, this);
		return um.FMatch(pop, pexpr, pmodel);
	}

	if (EdslopSort == pop->Edslop() || EdslopLimit == pop->Edslop())
	{
		return FMatchOrderLimit(pop, pexpr, pmodel);
	}

	if (EdslopWindowRows == pop->Edslop() ||
		EdslopWindowFrame == pop->Edslop())
	{
		return FMatchWindow(pop, pexpr, pmodel);
	}
	if (EdslopRowNumber == pop->Edslop())
	{
		return FMatchRowNumber(pop, pexpr, pmodel);
	}

	// AssertMaxOneRow is a target-only semantic macro. Its live ORCA shape is
	// intentionally not reverse-matched as a generic Assert because the scalar
	// predicate and row-number shell must remain an indivisible implementation.
	if (EdslopAssertMaxOneRow == pop->Edslop())
	{
		return false;
	}

	// InnerJoin/LeftJoin<a a>: bind the equi-join key columns to the two <a>
	// symbols, keep non-equi conjuncts as residual, and recurse both relational
	// children. Like Filter/Proj, the join predicate (child[2]) is scalar structure
	// only operator-specific code reads, so join does not go through generic child
	// recursion (see CDSLJoinMatcher, doc M2).
	if (EdslopInnerJoin == pop->Edslop() || EdslopLeftJoin == pop->Edslop() ||
		EdslopFullJoin == pop->Edslop() ||
		EdslopSemiJoin == pop->Edslop() ||
		EdslopSemiApply == pop->Edslop() ||
		EdslopAntiJoin == pop->Edslop() ||
		EdslopAntiApply == pop->Edslop() ||
		EdslopAntiJoinNotIn == pop->Edslop() ||
		EdslopAntiApplyNotIn == pop->Edslop() ||
		EdslopInnerApply == pop->Edslop() ||
		EdslopLeftOuterApply == pop->Edslop())
	{
		CDSLJoinMatcher jm(m_mp, this, m_prule);
		return jm.FMatch(pop, pexpr, pmodel);
	}

	// operator-identity gate for directly represented logical operators.
	const COperator::EOperatorId eopidTemplate = pop->Eopid();
	if (COperator::EopSentinel == eopidTemplate ||
		eopidTemplate != pexpr->Pop()->Eopid())
	{
		return false;
	}

	// Symbol-bearing operators were handled by their dedicated matchers above.
	return FMatchChildren(pop, pexpr, pmodel);
}

// EOF
