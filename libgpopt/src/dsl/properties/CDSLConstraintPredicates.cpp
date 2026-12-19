// Predicate structure, scope partitions and dependencies of captured inputs.
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include <unordered_set>
#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/ir/CDSLOpTraversal.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "../scalar/CDSLBoolean.h"

using namespace gpopt;

namespace
{
BOOL
FTargetContainsSymbol(const CDSLOp *op,
					  const CDSLExpressionDefinitions *definitions,
					  const CDSLSymbol *symbol)
{
	if (nullptr == definitions || nullptr == symbol)
		return false;
	return dslir::FAnyOp(op, [definitions, symbol](const CDSLOp &node) {
		const auto *ports = node.Pdrgpsym();
		for (ULONG i = 0; i < ports->Size(); ++i)
		{
			const auto *port = (*ports)[i];
			if (port == symbol || definitions->FUses(port, symbol))
				return true;
		}
		return false;
	});
}
}  // namespace

BOOL
CDSLConstraintChecker::FCheckPredicateDomainSplit(
	const CDSLRule *prule, const CDSLConstraint *pcon,
	const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (!CDSLConstraint::FValidPartitionPorts(pdrgpsym)) return false;

	// Positions 1..6 are an atomic target-side decomposition. Accepting a
	// partially bound mixture would let independently matched artifacts disagree
	// with the partition recomputed by the instantiator.
	for (ULONG ul = 1; ul <= 6; ul++)
	{
		if (EdslsideTarget != (*pdrgpsym)[ul]->Eside() ||
			(nullptr != pmodel->PvalLookup((*pdrgpsym)[ul]) &&
			 !pmodel->FDerivedBinding((*pdrgpsym)[ul])))
		{
			return false;
		}
		for (ULONG ulOther = ul + 1; ulOther <= 6; ulOther++)
		{
			if ((*pdrgpsym)[ul] == (*pdrgpsym)[ulOther])
			{
				return false;
			}
		}
	}
	if (nullptr == pmodel->PexprPred((*pdrgpsym)[0]) &&
		EdslsideTarget != (*pdrgpsym)[0]->Eside())
	{
		return false;
	}

	// Partitioning changes conjunction evaluation order. Admit it only when the
	// rule explicitly asks the ordinary scalar checker to establish both safety
	// properties on the complete source predicate. This keeps the split
	// constraint structural and reuses the same proof guards as every other DSL
	// rewrite that moves scalar evaluation.
	BOOL fErrorFree = false;
	BOOL fDeterministic = false;
	CDSLConstraintArray *pdrgpcon = prule->Pdrgpcon();
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pconProperty = (*pdrgpcon)[ul];
		if (EdslconPredicateEq == pconProperty->Edslcon() ||
			EdslconAttrsEq == pconProperty->Edslcon())
		{
			for (ULONG ulArg = 0; ulArg < pconProperty->Pdrgpsym()->Size();
				 ulArg++)
			{
				for (ULONG ulOutput = 1; ulOutput <= 6; ulOutput++)
				{
					if ((*pconProperty->Pdrgpsym())[ulArg] ==
						(*pdrgpsym)[ulOutput])
					{
						return false;
					}
				}
			}
		}
		if (1 != pconProperty->Pdrgpsym()->Size())
		{
			continue;
		}
		const CDSLSymbol *psymProperty = (*pconProperty->Pdrgpsym())[0];
		if (psymProperty == (*pdrgpsym)[0])
		{
			fErrorFree = fErrorFree ||
				EdslconErrorFree == pconProperty->Edslcon();
			fDeterministic = fDeterministic ||
				EdslconDeterministic == pconProperty->Edslcon();
		}
	}
	if (!fErrorFree || !fDeterministic)
	{
		return false;
	}

	CAutoRef<CColRefSet> left(CDSLColumnDomain::PcrsBinding(m_mp, pmodel->PvalLookup((*pdrgpsym)[7])));
	CAutoRef<CColRefSet> right(CDSLColumnDomain::PcrsBinding(m_mp, pmodel->PvalLookup((*pdrgpsym)[8])));
	return nullptr != left.Value() && nullptr != right.Value() && left->IsDisjoint(right.Value());
}

BOOL
CDSLConstraintChecker::FCheckPredicateFalse(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (nullptr == pdrgpsym || 1 != pdrgpsym->Size() ||
		EdslsymPred != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}
	CExpression *pexprPred = pmodel->PexprPred((*pdrgpsym)[0]);
	return nullptr != pexprPred && CUtils::FScalarConstFalse(pexprPred);
}

BOOL
CDSLConstraintChecker::FBindPredicateAnd(const CDSLRule *rule, const CDSLConstraint *constraint,
										CDSLModel *model, CDSLInstantiator &materializer) const
{
	const auto *ports = constraint->Pdrgpsym();
	if (!ports || 3 != ports->Size()) return false;
	for (ULONG i = 0; i < ports->Size(); ++i)
		if (EdslsymPred != (*ports)[i]->Esymkind()) return false;

	const auto *output = (*ports)[0];
	if (EdslsideTarget != output->Eside() ||
		!FTargetContainsSymbol(rule->PfragTgt()->PopRoot(), rule->Pexprdefs(), output))
		return false;
	auto *lhs = model->PexprPred((*ports)[1]);
	auto *rhs = model->PexprPred((*ports)[2]);
	if (!lhs || !rhs) return false;

	CAutoRef<CExpression> left(materializer.PexprInstantiateBinding(rule, (*ports)[1], model));
	CAutoRef<CExpression> right(materializer.PexprInstantiateBinding(rule, (*ports)[2], model));
	if (!left.Value() || !right.Value()) return false;
	const BOOL aliased = left.Value() != lhs || right.Value() != rhs;
	CAutoRef<CExpression> result(dslscalar::PexprBooleanConnective(
		m_mp, left.Reset(), right.Reset(), true));

	auto *existing = model->PexprPred(output);
	if (existing && !CDSLMatchView::FSameCapturedExpression(existing, result.Value())) return false;
	// An alias may have a separate capture. Both views must agree on the conjunction.
	if (aliased)
	{
		lhs->AddRef();
		rhs->AddRef();
		CAutoRef<CExpression> expected(dslscalar::PexprBooleanConnective(m_mp, lhs, rhs, true));
		if (!CDSLMatchView::FSameCapturedExpression(existing ? existing : result.Value(), expected.Value()))
			return false;
	}
	return existing || model->FBindDerived(output, result.Value());
}

BOOL
CDSLConstraintChecker::FCheckPredicateNegation(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (nullptr == pdrgpsym || 2 != pdrgpsym->Size() ||
		EdslsymPred != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymPred != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CExpression *pexprInput = pmodel->PexprPred((*pdrgpsym)[1]);
	if (nullptr == pexprInput)
	{
		return false;
	}
	CExpression *pexprResult = pmodel->PexprPred((*pdrgpsym)[0]);
	if (nullptr == pexprResult)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	pexprInput->AddRef();
	CExpression *pexprExpected = dslscalar::PexprBuildNegation(
		m_mp, pexprInput, EdslconPredicateNotTrue == pcon->Edslcon());
	const BOOL fMatches = CDSLMatchView::FSameCapturedExpression(pexprResult, pexprExpected);
	pexprExpected->Release();
	return fMatches;
}

BOOL
CDSLConstraintChecker::FCheckPredicateNullRejecting(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (nullptr == pdrgpsym || 2 != pdrgpsym->Size() ||
		EdslsymPred != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CExpression *pexprPredicate = pmodel->PexprPred((*pdrgpsym)[0]);
	CColRefArray *pdrgpcrAttrs = pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
	if (nullptr == pexprPredicate || nullptr == pdrgpcrAttrs ||
		0 == pdrgpcrAttrs->Size())
	{
		return false;
	}
	CColRefSet *pcrsAttrs = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsAttrs->Include(pdrgpcrAttrs);
	const BOOL fRejecting =
		CPredicateUtils::FNullRejecting(m_mp, pexprPredicate, pcrsAttrs);
	pcrsAttrs->Release();
	return fRejecting;
}

BOOL
CDSLConstraintChecker::FCheckPredicateNullSafeEq(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (nullptr == pdrgpsym || 3 != pdrgpsym->Size() ||
		EdslsymPred != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}
	CColRefArray *pdrgpcrLeft = pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
	CColRefArray *pdrgpcrRight = pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
	if (!CDSLMatchView::FNullSafeEqComparableColumns(pdrgpcrLeft, pdrgpcrRight))
	{
		return false;
	}
	CExpression *pexprBound = pmodel->PexprPred((*pdrgpsym)[0]);
	if (nullptr == pexprBound)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	CExpression *pexprExpected =
		CPredicateUtils::PexprINDFConjunction(m_mp, pdrgpcrLeft, pdrgpcrRight);
	const BOOL fMatches = CDSLMatchView::FSameCapturedExpression(pexprBound, pexprExpected);
	pexprExpected->Release();
	return fMatches;
}

BOOL
CDSLConstraintChecker::FCheckTableShared(const CDSLRule *prule,
									 const CDSLConstraint *pcon) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() || (*pdrgpsym)[0] == (*pdrgpsym)[1] ||
		EdslsymTable != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymTable != (*pdrgpsym)[1]->Esymkind() ||
		EdslsideTarget != (*pdrgpsym)[0]->Eside() ||
		EdslsideTarget != (*pdrgpsym)[1]->Eside())
	{
		return false;
	}

	// References and legacy equalities describe the same shared-input identity.
	const auto *definitions = prule->Pexprdefs();
	std::unordered_set<const CDSLSymbol *> reachable{
		definitions->PsymRefRoot((*pdrgpsym)[0])};
	BOOL fChanged = true;
	while (fChanged)
	{
		fChanged = false;
		for (ULONG ul = 0; ul < prule->Pdrgpcon()->Size(); ul++)
		{
			const CDSLConstraint *peq = (*prule->Pdrgpcon())[ul];
			if (EdslconTableEq != peq->Edslcon())
			{
				continue;
			}
			const CDSLSymbol *left =
				definitions->PsymRefRoot((*peq->Pdrgpsym())[0]);
			const CDSLSymbol *right =
				definitions->PsymRefRoot((*peq->Pdrgpsym())[1]);
			if (reachable.count(left))
			{
				fChanged = reachable.insert(right).second || fChanged;
			}
			if (reachable.count(right))
			{
				fChanged = reachable.insert(left).second || fChanged;
			}
		}
	}
	return 0 < reachable.count(definitions->PsymRefRoot((*pdrgpsym)[1]));
}

BOOL
CDSLConstraintChecker::FCheckDepsDisjoint(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		(EdslsymAttrs != (*pdrgpsym)[1]->Esymkind() &&
		 EdslsymSchema != (*pdrgpsym)[1]->Esymkind()))
	{
		return false;
	}

	const CDSLSymbol *psymLeft = (*pdrgpsym)[0];
	const CDSLSymbol *psymRight = (*pdrgpsym)[1];
	if (EdslsymExpr == psymLeft->Esymkind() &&
		EdslsymSchema == psymRight->Esymkind())
	{
		return CDSLExprListUtils::FDepsDisjoint(
			m_mp, pmodel->PexprExpr(psymLeft),
			pmodel->PdrgpcrSchema(psymRight));
	}

	auto pcrsDependencies = [this, pmodel](const CDSLSymbol *psym) {
		CColRefSet *pcrs = GPOS_NEW(m_mp) CColRefSet(m_mp);
		switch (psym->Esymkind())
		{
			case EdslsymTable:
			{
				CExpression *pexpr = pmodel->PexprTable(psym);
				if (nullptr == pexpr)
				{
					pcrs->Release();
					return static_cast<CColRefSet *>(nullptr);
				}
				pcrs->Include(pexpr->DeriveOuterReferences());
				break;
			}
			case EdslsymAttrs:
				if (nullptr == pmodel->PdrgpcrAttrs(psym))
				{
					pcrs->Release();
					return static_cast<CColRefSet *>(nullptr);
				}
				pcrs->Include(pmodel->PdrgpcrAttrs(psym));
				break;
			case EdslsymSchema:
				if (nullptr == pmodel->PdrgpcrSchema(psym))
				{
					pcrs->Release();
					return static_cast<CColRefSet *>(nullptr);
				}
				pcrs->Include(pmodel->PdrgpcrSchema(psym));
				break;
			case EdslsymPred:
			case EdslsymExpr:
			case EdslsymWindow:
			{
				CExpression *pexpr = EdslsymPred == psym->Esymkind()
					? pmodel->PexprPred(psym)
					: (EdslsymExpr == psym->Esymkind()
						   ? pmodel->PexprExpr(psym)
						   : pmodel->PexprWindow(psym));
				if (nullptr == pexpr)
				{
					pcrs->Release();
					return static_cast<CColRefSet *>(nullptr);
				}
				pcrs->Include(pexpr->DeriveUsedColumns());
				break;
			}
			case EdslsymOrder:
			{
				COrderSpecArray *pdrgpos = pmodel->PdrgposOrder(psym);
				if (nullptr == pdrgpos)
				{
					pcrs->Release();
					return static_cast<CColRefSet *>(nullptr);
				}
				CColRefSet *pcrsOrder = COrderSpec::GetColRefSet(m_mp, pdrgpos);
				pcrs->Include(pcrsOrder);
				pcrsOrder->Release();
				break;
			}
			case EdslsymFrame:
			{
				CWindowFrameArray *pdrgpwf = pmodel->PdrgpwfFrame(psym);
				if (nullptr == pdrgpwf)
				{
					pcrs->Release();
					return static_cast<CColRefSet *>(nullptr);
				}
				for (ULONG ul = 0; ul < pdrgpwf->Size(); ul++)
				{
					pcrs->Include((*pdrgpwf)[ul]->PcrsUsed());
				}
				break;
			}
			default:
				pcrs->Release();
				return static_cast<CColRefSet *>(nullptr);
		}
		return pcrs;
	};

	CColRefSet *pcrsLeft = pcrsDependencies(psymLeft);
	CColRefSet *pcrsRight = pcrsDependencies(psymRight);
	if (nullptr == pcrsLeft || nullptr == pcrsRight)
	{
		CRefCount::SafeRelease(pcrsLeft);
		CRefCount::SafeRelease(pcrsRight);
		return false;
	}
	const BOOL fDisjoint = pcrsLeft->IsDisjoint(pcrsRight);
	pcrsRight->Release();
	pcrsLeft->Release();
	return fDisjoint;
}
