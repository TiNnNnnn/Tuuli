//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLLegacyFilterMatcher.cpp
//
//	@doc:
//		Implementation of the Filter-chain <-> conjunctive-Select matcher (see
//		CDSLLegacyFilterMatcher.h). Migrates the SEMANTICS of WeTune FilterMatcher /
//		FilterChain / FilterAssignments: subset match + reorder + residual.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "CDSLLegacyFilterMatcher.h"
#include "../match/CDSLFilterCarrier.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"

#include "gpos/base.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/operators/CPredicateUtils.h"

using namespace gpopt;

using namespace gpopt::dslfilter;

namespace
{
// ORCA may retain adjacent Select nodes in separate Memo groups or normalize
// them into one AND predicate. Present both physical forms as one Filter chain
// to the DSL matcher and return the relational child left after consuming the
// requested Filter placeholders. A constraint that explicitly partitions a
// complete predicate domain may request the whole adjacent Select chain.
CExpression *
PexprCollectSelectChain(CMemoryPool *mp, CExpression *pexprSelect,
						ULONG ulRequiredFilters, BOOL fCollectAll,
						CExpressionArray *pdrgpexprConj)
{
	CExpression *pexprCurrent = pexprSelect;
	while (COperator::EopLogicalSelect == pexprCurrent->Pop()->Eopid() &&
		   2 == pexprCurrent->Arity())
	{
		CExpressionArray *pdrgpexprLevel =
			CPredicateUtils::PdrgpexprConjuncts(mp, (*pexprCurrent)[1]);
		CUtils::AddRefAppend(pdrgpexprConj, pdrgpexprLevel);
		pdrgpexprLevel->Release();
		pexprCurrent = (*pexprCurrent)[0];
		// A source rule may consume only the Filter nodes it declares. Descend
		// into another physical Select only when the conjuncts collected so far
		// cannot bind the remaining DSL Filter placeholders. This keeps a
		// one-Filter rule from silently absorbing an adjacent inner Filter.
		if (!fCollectAll && pdrgpexprConj->Size() >= ulRequiredFilters)
		{
			break;
		}
	}
	return pexprCurrent;
}
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLLegacyFilterMatcher::FBindFilterSymbols
//
//	@doc:
//		Bind one Filter's <p a> symbols: <p> (sym[0], Pred) to the conjunct
//		subtree, <a> (sym[1], Attrs) to the conjunct's used columns. FBind
//		enforces equality classes (a rebind to a different artifact fails).
//---------------------------------------------------------------------------
BOOL
CDSLLegacyFilterMatcher::FBindFilterSymbols(const CDSLOp *popFilter,
									  CExpression *pexprConj,
									  CExpression *pexprBase,
									  CDSLModel *pmodel) const
{
	GPOS_ASSERT(EdslopFilter == popFilter->Edslop());

	CDSLSymbolArray *pdrgpsym = popFilter->Pdrgpsym();
	// Filter schema is <p local> or <p local outer>.
	if (nullptr == pdrgpsym ||
		(2 != pdrgpsym->Size() && 3 != pdrgpsym->Size()) ||
		nullptr == pexprBase)
	{
		return false;
	}
	const CDSLSymbol *psymPred = (*pdrgpsym)[0];

	// <p> -> the conjunct predicate subtree
	if (!pmodel->FBind(psymPred, pexprConj))
	{
		return false;
	}

	// Materialize dependency vectors with the same partitioning helper used by
	// rollback-free candidate selection below. FBind AddRefs arrays, so release
	// each local reference after binding.
	if (2 == pdrgpsym->Size())
	{
		CColRefArray *pdrgpcrDeps = CDSLColumnDomain::PdrgpcrFilterDependencies(
			m_mp, popFilter, pexprConj, pexprBase, 1);
		BOOL fBound = pmodel->FBind((*pdrgpsym)[1], pdrgpcrDeps);
		pdrgpcrDeps->Release();
		return fBound;
	}

	CColRefArray *pdrgpcrLocal = CDSLColumnDomain::PdrgpcrFilterDependencies(
		m_mp, popFilter, pexprConj, pexprBase, 1);
	CColRefArray *pdrgpcrOuter = CDSLColumnDomain::PdrgpcrFilterDependencies(
		m_mp, popFilter, pexprConj, pexprBase, 2);
	BOOL fBound = pmodel->FBind((*pdrgpsym)[1], pdrgpcrLocal) &&
		pmodel->FBind((*pdrgpsym)[2], pdrgpcrOuter);
	pdrgpcrLocal->Release();
	pdrgpcrOuter->Release();
	return fBound;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLLegacyFilterMatcher::FAssign
//
//	@doc:
//		Assign DSL Filters[ulFilter..ulFilters) to compatible conjuncts,
//		preferring distinct conjuncts before normalized duplicate reuse and
//		backtracking on failure. Search is deliberately side-effect free: writing
//		bindings while exploring poisoned later branches because CDSLModel has no
//		rollback operation. Once a complete compatible assignment is found,
//		FMatch commits every binding exactly once.
//---------------------------------------------------------------------------
namespace
{

// PredicateDomainSplit reasons about one complete source predicate. When that
// predicate is defined by PredicateAnd, a Filter carrying either operand must
// consume adjacent physical Select wrappers: those wrappers are normalization
// artifacts of the same logical conjunction, not independent DSL boundaries.
// This follows symbol definitions rather than a rule or operator identity.
BOOL
FRequiresCompleteSelectChain(const CDSLRule *prule, const CDSLOp *popFilter)
{
	if (nullptr == prule || nullptr == popFilter ||
		nullptr == popFilter->Pdrgpsym() ||
		3 != popFilter->Pdrgpsym()->Size())
	{
		return false;
	}

	const CDSLSymbol *psymPredicate = (*popFilter->Pdrgpsym())[0];
	CDSLConstraintArray *pdrgpcon = prule->Pdrgpcon();
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		if (EdslconPredicateDomainSplit != pcon->Edslcon())
		{
			continue;
		}
		CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
		if (9 != pdrgpsym->Size())
		{
			continue;
		}
		const CDSLSymbol *psymComplete = (*pdrgpsym)[0];
		if (prule->Pexprdefs()->FUses(psymComplete, psymPredicate))
		{
			return true;
		}
	}
	return false;
}

}  // namespace


BOOL
CDSLLegacyFilterMatcher::FBaseAssignmentCompatible(
	const CDSLOp *popFilter, const CDSLOp *popBase,
	CExpression *pexprBase, CExpression *pexprCandidate) const
{
	if (nullptr == m_prule || nullptr == popBase || nullptr == pexprBase ||
		(EdslopInnerJoin != popBase->Edslop() &&
		 EdslopLeftJoin != popBase->Edslop()) ||
		3 != pexprBase->Arity() || nullptr == popBase->Pdrgpsym() ||
		2 != popBase->Pdrgpsym()->Size() || nullptr == popFilter->Pdrgpsym() ||
		(2 != popFilter->Pdrgpsym()->Size() &&
		 3 != popFilter->Pdrgpsym()->Size()))
	{
		return true;
	}

	const COperator::EOperatorId eopidExpected =
		EdslopInnerJoin == popBase->Edslop()
			? COperator::EopLogicalInnerJoin
			: COperator::EopLogicalLeftOuterJoin;
	if (eopidExpected != pexprBase->Pop()->Eopid())
	{
		return true;
	}

	CColRefArray *pdrgpcrLeft = GPOS_NEW(m_mp) CColRefArray(m_mp);
	CColRefArray *pdrgpcrRight = GPOS_NEW(m_mp) CColRefArray(m_mp);
	CDSLMatchView::ExtractPlainJoinKeys(pexprBase, pdrgpcrLeft, pdrgpcrRight);
	BOOL fLinked = false;
	BOOL fCompatible = false;
	CDSLSymbolArray *pdrgpsymFilter = popFilter->Pdrgpsym();
	for (ULONG ulSymbol = 1; ulSymbol < pdrgpsymFilter->Size(); ulSymbol++)
	{
		const CDSLSymbol *psymFilterAttrs = (*pdrgpsymFilter)[ulSymbol];
		const BOOL fLinkedLeft = FDirectEquality(
			m_prule, EdslconAttrsEq, psymFilterAttrs,
			(*popBase->Pdrgpsym())[0]);
		const BOOL fLinkedRight = FDirectEquality(
			m_prule, EdslconAttrsEq, psymFilterAttrs,
			(*popBase->Pdrgpsym())[1]);
		if (!fLinkedLeft && !fLinkedRight)
		{
			continue;
		}

		fLinked = true;
		CColRefArray *pdrgpcrDeps = CDSLColumnDomain::PdrgpcrFilterDependencies(
			m_mp, popFilter, pexprCandidate, pexprBase, ulSymbol);
		fCompatible =
			(fLinkedLeft && 0 < pdrgpcrLeft->Size() &&
			 CColRef::Equals(pdrgpcrDeps, pdrgpcrLeft)) ||
			(fLinkedRight && 0 < pdrgpcrRight->Size() &&
			 CColRef::Equals(pdrgpcrDeps, pdrgpcrRight));
		// A BottomUp RBO sees only the translator's inner-join orientation. The
		// actual candidate can therefore use the opposite member of the same join
		// equality while a commuted match view binds the source template side named
		// by AttrsEq. This is safe only for InnerJoin; outer-join sides are not
		// interchangeable.
		if (!fCompatible && COperator::EopLogicalInnerJoin == eopidExpected)
		{
			fCompatible =
				(fLinkedLeft && 0 < pdrgpcrRight->Size() &&
				 CColRef::Equals(pdrgpcrDeps, pdrgpcrRight)) ||
				(fLinkedRight && 0 < pdrgpcrLeft->Size() &&
				 CColRef::Equals(pdrgpcrDeps, pdrgpcrLeft));
		}
		pdrgpcrDeps->Release();
		if (!fCompatible)
		{
			break;
		}
	}
	pdrgpcrRight->Release();
	pdrgpcrLeft->Release();
	return !fLinked || fCompatible;
}

BOOL
CDSLLegacyFilterMatcher::FAssignmentCompatible(
	const CDSLOp **rgpopFilters, ULONG ulFilter,
	CExpressionArray *pdrgpexprConj, const ULONG *rgulAssigned,
	const CDSLOp *popBase, CExpression *pexprBase,
	CExpression *pexprCandidate) const
{
	CDSLSymbolArray *pdrgpsymCandidate =
		rgpopFilters[ulFilter]->Pdrgpsym();
	GPOS_ASSERT(nullptr != pdrgpsymCandidate &&
				(2 == pdrgpsymCandidate->Size() ||
				 3 == pdrgpsymCandidate->Size()));
	const CDSLSymbol *psymPredCandidate = (*pdrgpsymCandidate)[0];

	for (ULONG ulPrevious = 0; ulPrevious < ulFilter; ulPrevious++)
	{
		CDSLSymbolArray *pdrgpsymPrevious =
			rgpopFilters[ulPrevious]->Pdrgpsym();
		GPOS_ASSERT(nullptr != pdrgpsymPrevious &&
					(2 == pdrgpsymPrevious->Size() ||
					 3 == pdrgpsymPrevious->Size()));
		CExpression *pexprPrevious =
			(*pdrgpexprConj)[rgulAssigned[ulPrevious]];

		// Compare the exact dependency partitions selected by AttrsEq. This must
		// mirror final binding because the model has no rollback after a conjunct
		// assignment is committed.
		for (ULONG ulCandidate = 1; ulCandidate < pdrgpsymCandidate->Size();
			 ulCandidate++)
		{
			for (ULONG ulPreviousSym = 1;
				 ulPreviousSym < pdrgpsymPrevious->Size(); ulPreviousSym++)
			{
				if (FDirectEquality(
						m_prule, EdslconAttrsEq,
						(*pdrgpsymCandidate)[ulCandidate],
						(*pdrgpsymPrevious)[ulPreviousSym]))
				{
					CColRefArray *pdrgpcrCandidate =
						CDSLColumnDomain::PdrgpcrFilterDependencies(
							m_mp, rgpopFilters[ulFilter], pexprCandidate,
							pexprBase, ulCandidate);
					CColRefArray *pdrgpcrPrevious =
						CDSLColumnDomain::PdrgpcrFilterDependencies(
							m_mp, rgpopFilters[ulPrevious], pexprPrevious,
							pexprBase, ulPreviousSym);
					const BOOL fEqual = CColRef::Equals(
						pdrgpcrCandidate, pdrgpcrPrevious);
					pdrgpcrPrevious->Release();
					pdrgpcrCandidate->Release();
					if (!fEqual)
					{
						return false;
					}
				}
			}
		}
		if (FDirectEquality(m_prule, EdslconPredicateEq,
						psymPredCandidate, (*pdrgpsymPrevious)[0]) &&
			!pexprCandidate->Matches(pexprPrevious))
		{
			return false;
		}
	}
	return FBaseAssignmentCompatible(rgpopFilters[ulFilter], popBase,
								 pexprBase, pexprCandidate);
}

BOOL
CDSLLegacyFilterMatcher::FAssign(const CDSLOp **rgpopFilters, ULONG ulFilters,
						   ULONG ulFilter, CExpressionArray *pdrgpexprConj,
						   const CDSLOp *popBase, CExpression *pexprBase,
						   BOOL *rgfUsed, ULONG *rgulAssigned) const
{
	if (ulFilter == ulFilters)
	{
		// When more conjuncts than Filter nodes are available, structural
		// compatibility alone cannot identify which conjunct a typed expression
		// constraint intends to consume. Validate the complete tentative
		// assignment in a disposable model so failure backtracks to the next
		// conjunct without polluting the caller's bindings.
		if (nullptr == m_prule || pdrgpexprConj->Size() <= ulFilters)
		{
			return true;
		}
		CDSLModel *pmodelProbe = GPOS_NEW(m_mp) CDSLModel(m_mp);
		BOOL fCompatible = true;
		for (ULONG ul = 0; fCompatible && ul < ulFilters; ul++)
		{
			fCompatible = FBindFilterSymbols(
				rgpopFilters[ul], (*pdrgpexprConj)[rgulAssigned[ul]],
				pexprBase, pmodelProbe);
		}
		if (fCompatible)
		{
			fCompatible = m_pmatcher->FMatch(popBase, pexprBase, pmodelProbe);
		}
		if (fCompatible)
		{
			RecordResidual(pdrgpexprConj, rgfUsed, pmodelProbe);
			CDSLConstraintChecker checker(m_mp);
			fCompatible = checker.FCheck(m_prule, pmodelProbe);
		}
		pmodelProbe->Release();
		return fCompatible;
	}

	const ULONG ulConj = pdrgpexprConj->Size();

	// Prefer a structural 1:1 assignment. If none works, allow reuse: ORCA's
	// predicate normalizer removes duplicate AND children before xforms run, so
	// Filter(p, Filter(p, child)) has the canonical view Select(child, p). DSL
	// variables are not required to bind different values, making this a valid
	// specialization of the source pattern rather than a weakened constraint.
	for (ULONG ulPass = 0; ulPass < 2; ulPass++)
	{
		for (ULONG ul = 0; ul < ulConj; ul++)
		{
			const BOOL fAlreadyUsed = rgfUsed[ul];
			if ((0 == ulPass && fAlreadyUsed) ||
				(1 == ulPass && !fAlreadyUsed))
			{
				continue;
			}
			CExpression *pexprCandidate = (*pdrgpexprConj)[ul];
			if (!FAssignmentCompatible(rgpopFilters, ulFilter, pdrgpexprConj,
								   rgulAssigned, popBase, pexprBase,
								   pexprCandidate))
			{
				continue;
			}

			rgfUsed[ul] = true;
			rgulAssigned[ulFilter] = ul;
			if (FAssign(rgpopFilters, ulFilters, ulFilter + 1,
						pdrgpexprConj, popBase, pexprBase, rgfUsed,
						rgulAssigned))
			{
				return true;
			}
			// A conjunct selected by an earlier Filter remains consumed when this
			// branch releases its virtual duplicate assignment.
			rgfUsed[ul] = fAlreadyUsed;
		}
	}
	return false;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLLegacyFilterMatcher::RecordResidual
//
//	@doc:
//		Collect the conjuncts no DSL Filter consumed and hand them to the model
//		(AddRef'd; the model owns the array). Even when empty, record an empty
//		array so the instantiator can tell "filter was split, nothing left over"
//		from "no filter at all".
//---------------------------------------------------------------------------
void
CDSLLegacyFilterMatcher::RecordResidual(CExpressionArray *pdrgpexprConj,
								  const BOOL *rgfUsed, CDSLModel *pmodel) const
{
	CExpressionArray *pdrgpexprResidual = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	const ULONG ulConj = pdrgpexprConj->Size();
	for (ULONG ul = 0; ul < ulConj; ul++)
	{
		if (!rgfUsed[ul])
		{
			CExpression *pexpr = (*pdrgpexprConj)[ul];
			pexpr->AddRef();
			pdrgpexprResidual->Append(pexpr);
		}
	}
	pmodel->SetResidualConjuncts(pdrgpexprResidual);
}

BOOL
CDSLLegacyFilterMatcher::FMatchSelectChain(const CDSLOp *popFilterRoot,
	CExpression *pexprSelect, CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr == m_prule || !m_prule->FUsesTypedBindings());
	// 1. peel the DSL Filter chain down to its non-Filter base op.
	const CDSLOp *rgpopFilters[MaxFilterChain];
	ULONG ulFilters = 0;
	const CDSLOp *popBase = PopCollectChain(
		popFilterRoot, rgpopFilters, MaxFilterChain, &ulFilters);
	if (nullptr == popBase)
	{
		return false;
	}

	// Treat adjacent Select nodes and one conjunctive Select as the same DSL
	// Filter-chain representation. Every collected predicate remains available
	// for assignment/residual preservation; only the physical wrappers disappear
	// from the read-only match view.
	CExpressionArray *pdrgpexprConj = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	const BOOL fCompletePredicate =
		1 == ulFilters && nullptr != rgpopFilters[0]->Pdrgpsym() &&
		3 == rgpopFilters[0]->Pdrgpsym()->Size();
	const BOOL fCollectAllSelects =
		fCompletePredicate &&
		FRequiresCompleteSelectChain(m_prule, rgpopFilters[0]);
	CExpression *pexprBase =
		PexprCollectSelectChain(m_mp, pexprSelect, ulFilters,
							fCollectAllSelects, pdrgpexprConj);

	const ULONG ulConj = pdrgpexprConj->Size();

	BOOL fMatched = false;
	// Filter<p,local,outer> is an explicit complete-predicate binding.  Unlike
	// the historical two-symbol Filter-chain form, it must not silently select
	// one conjunct: a rewrite that absorbs this Filter (for example into a
	// SemiJoin predicate) would otherwise lose the unselected correlations.
	if (fCompletePredicate)
	{
		CExpressionArray *pdrgpexprPred = GPOS_NEW(m_mp) CExpressionArray(m_mp);
		CUtils::AddRefAppend(pdrgpexprPred, pdrgpexprConj);
		CExpression *pexprPred =
			CPredicateUtils::PexprConjunction(m_mp, pdrgpexprPred);
		if (FBindFilterSymbols(rgpopFilters[0], pexprPred,
							   pexprBase, pmodel) &&
			m_pmatcher->FMatch(popBase, pexprBase, pmodel))
		{
			BOOL *rgfUsed = GPOS_NEW_ARRAY(m_mp, BOOL, ulConj);
			for (ULONG ul = 0; ul < ulConj; ul++)
			{
				rgfUsed[ul] = true;
			}
			RecordResidual(pdrgpexprConj, rgfUsed, pmodel);
			GPOS_DELETE_ARRAY(rgfUsed);
			fMatched = true;
		}
		pexprPred->Release();
		pdrgpexprConj->Release();
		return fMatched;
	}
	// A shorter normalized conjunction may represent a longer Filter chain when
	// duplicate predicates were eliminated before xform exploration.
	if (0 < ulConj)
	{
		BOOL *rgfUsed = GPOS_NEW_ARRAY(m_mp, BOOL, ulConj);
		ULONG *rgulAssigned = GPOS_NEW_ARRAY(m_mp, ULONG, ulFilters);
		for (ULONG ul = 0; ul < ulConj; ul++)
		{
			rgfUsed[ul] = false;
		}

		// 3a. assign each DSL Filter to a distinct conjunct (subset + reorder).
		if (FAssign(rgpopFilters, ulFilters, 0 /*ulFilter*/, pdrgpexprConj,
					popBase, pexprBase, rgfUsed, rgulAssigned))
		{
			BOOL fBound = true;
			for (ULONG ul = 0; fBound && ul < ulFilters; ul++)
			{
				fBound = FBindFilterSymbols(
					rgpopFilters[ul], (*pdrgpexprConj)[rgulAssigned[ul]],
					pexprBase,
					pmodel);
			}
			// 3b. the chain base recurses against the Select's relational child.
			if (fBound &&
				m_pmatcher->FMatch(popBase, pexprBase, pmodel))
			{
				// 3c. carry the unconsumed conjuncts forward.
				RecordResidual(pdrgpexprConj, rgfUsed, pmodel);
				fMatched = true;
			}
		}

		GPOS_DELETE_ARRAY(rgulAssigned);
		GPOS_DELETE_ARRAY(rgfUsed);
	}

	pdrgpexprConj->Release();
	return fMatched;
}

// EOF
