// Relational keys, nullability and correlation operands derived from a matched input.
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"

#include "gpopt/base/CCastUtils.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CKeyCollection.h"
#include "gpopt/base/CMaxCard.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarIdent.h"

using namespace gpopt;

namespace
{
// Unique and NotNull accept the table and attribute ports in either order.
BOOL
FBoundTableAttrs(const CDSLConstraint *constraint, const CDSLModel *model,
				 CExpression **table, CColRefArray **columns)
{
	const auto *symbols = constraint->Pdrgpsym();
	if (2 != symbols->Size())
		return false;
	const ULONG rel = EdslsymTable == (*symbols)[0]->Esymkind() ? 0 : 1;
	if (EdslsymTable != (*symbols)[rel]->Esymkind() ||
		EdslsymAttrs != (*symbols)[1 - rel]->Esymkind())
		return false;
	*table = model->PexprTable((*symbols)[rel]);
	*columns = model->PdrgpcrAttrs((*symbols)[1 - rel]);
	return nullptr != *table && nullptr != *columns;
}

BOOL
FPredicateFixesColumn(CExpression *pexprPred, const CColRef *pcr)
{
	if (CPredicateUtils::FAnd(pexprPred))
	{
		for (ULONG ul = 0; ul < pexprPred->Arity(); ul++)
		{
			if (FPredicateFixesColumn((*pexprPred)[ul], pcr))
			{
				return true;
			}
		}
		return false;
	}
	if (!CPredicateUtils::IsEqualityOp(pexprPred))
	{
		return false;
	}

	CExpression *pexprLeft = (*pexprPred)[0];
	CExpression *pexprRight = (*pexprPred)[1];
	const BOOL fLeftConst =
		COperator::EopScalarConst == pexprLeft->Pop()->Eopid() ||
		CCastUtils::FBinaryCoercibleCastedConst(pexprLeft);
	const BOOL fRightConst =
		COperator::EopScalarConst == pexprRight->Pop()->Eopid() ||
		CCastUtils::FBinaryCoercibleCastedConst(pexprRight);
	return (fLeftConst &&
			(CCastUtils::FBinaryCoercibleCastedScId(pexprRight,
												 const_cast<CColRef *>(pcr)) ||
			 CUtils::FScalarIdent(pexprRight, const_cast<CColRef *>(pcr)))) ||
		   (fRightConst &&
			(CCastUtils::FBinaryCoercibleCastedScId(pexprLeft,
												 const_cast<CColRef *>(pcr)) ||
			 CUtils::FScalarIdent(pexprLeft, const_cast<CColRef *>(pcr))));
}

BOOL
FFilterFixesColumn(CExpression *pexpr, const CColRef *pcr)
{
	if (COperator::EopLogicalSelect != pexpr->Pop()->Eopid() ||
		2 != pexpr->Arity())
	{
		return false;
	}
	return FPredicateFixesColumn((*pexpr)[1], pcr) ||
		   FFilterFixesColumn((*pexpr)[0], pcr);
}

BOOL
FAttrsAndFixedColumnsCoverKey(CMemoryPool *mp, CExpression *pexpr,
							  const CColRefSet *pcrsAttrs,
							  CKeyCollection *pkc)
{
	if (nullptr == pcrsAttrs || nullptr == pkc)
	{
		return false;
	}

	for (ULONG ulKey = 0; ulKey < pkc->Keys(); ulKey++)
	{
		CColRefArray *pdrgpcrKey = pkc->PdrgpcrKey(mp, ulKey);
		BOOL fCovered = 0 < pdrgpcrKey->Size();
		for (ULONG ulCol = 0; fCovered && ulCol < pdrgpcrKey->Size(); ulCol++)
		{
			CColRef *pcrKey = (*pdrgpcrKey)[ulCol];
			fCovered = pcrsAttrs->FMember(pcrKey) ||
					   FFilterFixesColumn(pexpr, pcrKey);
		}
		pdrgpcrKey->Release();
		if (fCovered)
		{
			return true;
		}
	}
	return false;
}

const CColRef *
PcrEqualityOperand(CExpression *pexpr)
{
	if (COperator::EopScalarIdent == pexpr->Pop()->Eopid())
	{
		return CScalarIdent::PopConvert(pexpr->Pop())->Pcr();
	}
	if (CCastUtils::FBinaryCoercibleCastedScId(pexpr))
	{
		return CScalarIdent::PopConvert((*pexpr)[0]->Pop())->Pcr();
	}
	return nullptr;
}

BOOL
FEqualityColumns(CExpression *expr, const CColRef *&left, const CColRef *&right)
{
	if (2 != expr->Arity() || !CPredicateUtils::IsEqualityOp(expr)) return false;
	left = PcrEqualityOperand((*expr)[0]);
	right = PcrEqualityOperand((*expr)[1]);
	return left && right;
}

BOOL
FCollectCrossEqualityColumns(CExpression *pexprPred,
							 const CColRefSet *pcrsLocal,
							 const CColRefSet *pcrsOuter,
							 CColRefSet *pcrsSeenLocal,
							 CColRefSet *pcrsSeenOuter)
{
	if (CPredicateUtils::FAnd(pexprPred))
	{
		if (0 == pexprPred->Arity())
		{
			return false;
		}
		for (ULONG ul = 0; ul < pexprPred->Arity(); ul++)
		{
			if (!FCollectCrossEqualityColumns(
					(*pexprPred)[ul], pcrsLocal, pcrsOuter,
					pcrsSeenLocal, pcrsSeenOuter))
			{
				return false;
			}
		}
		return true;
	}
	const CColRef *pcrLeft, *pcrRight;
	if (!FEqualityColumns(pexprPred, pcrLeft, pcrRight)) return false;
	if (pcrsLocal->FMember(pcrLeft) && pcrsOuter->FMember(pcrRight))
	{
		pcrsSeenLocal->Include(const_cast<CColRef *>(pcrLeft));
		pcrsSeenOuter->Include(const_cast<CColRef *>(pcrRight));
		return true;
	}
	if (pcrsLocal->FMember(pcrRight) && pcrsOuter->FMember(pcrLeft))
	{
		pcrsSeenLocal->Include(const_cast<CColRef *>(pcrRight));
		pcrsSeenOuter->Include(const_cast<CColRef *>(pcrLeft));
		return true;
	}
	return false;
}

BOOL
FCorrelationEqualityHolds(CMemoryPool *mp, CExpression *pexprPred,
						  CColRefArray *pdrgpcrLocal,
						  CColRefArray *pdrgpcrOuter, BOOL complete = true)
{
	if (nullptr == pexprPred || nullptr == pdrgpcrLocal ||
		nullptr == pdrgpcrOuter || 0 == pdrgpcrLocal->Size() ||
		0 == pdrgpcrOuter->Size())
	{
		return false;
	}

	// One column per side makes disjointness and complete coverage direct id tests.
	if (1 == pdrgpcrLocal->Size() && 1 == pdrgpcrOuter->Size() &&
		!CPredicateUtils::FAnd(pexprPred))
	{
		const CColRef *left, *right;
		const auto local = (*pdrgpcrLocal)[0]->Id();
		const auto outer = (*pdrgpcrOuter)[0]->Id();
		return local != outer && FEqualityColumns(pexprPred, left, right) &&
			((left->Id() == local && right->Id() == outer) ||
			 (left->Id() == outer && right->Id() == local));
	}

	CColRefSet *pcrsLocal = GPOS_NEW(mp) CColRefSet(mp);
	CColRefSet *pcrsOuter = GPOS_NEW(mp) CColRefSet(mp);
	CColRefSet *pcrsSeenLocal = GPOS_NEW(mp) CColRefSet(mp);
	CColRefSet *pcrsSeenOuter = GPOS_NEW(mp) CColRefSet(mp);
	pcrsLocal->Include(pdrgpcrLocal);
	pcrsOuter->Include(pdrgpcrOuter);

	const BOOL fDisjoint = !pcrsLocal->FIntersects(pcrsOuter);
	const BOOL fEqualityOnly = fDisjoint && FCollectCrossEqualityColumns(
		pexprPred, pcrsLocal, pcrsOuter, pcrsSeenLocal, pcrsSeenOuter);
	const BOOL fComplete = fEqualityOnly && (!complete ||
		(pcrsSeenLocal->ContainsAll(pcrsLocal) &&
		 pcrsSeenOuter->ContainsAll(pcrsOuter)));

	pcrsSeenOuter->Release();
	pcrsSeenLocal->Release();
	pcrsOuter->Release();
	pcrsLocal->Release();
	return fComplete;
}

void
CollectConnectedColumns(CExpression *pexprPred,
						const CColRefSet *pcrsCandidate,
						const CColRefSet *pcrsJoined,
						CColRefSet *pcrsConnected)
{
	if (CPredicateUtils::FAnd(pexprPred))
	{
		for (ULONG ul = 0; ul < pexprPred->Arity(); ul++)
		{
			CollectConnectedColumns((*pexprPred)[ul], pcrsCandidate,
								pcrsJoined, pcrsConnected);
		}
		return;
	}
	const CColRef *pcrLeft, *pcrRight;
	if (!FEqualityColumns(pexprPred, pcrLeft, pcrRight)) return;
	if (pcrsCandidate->FMember(pcrLeft) && pcrsJoined->FMember(pcrRight))
	{
		pcrsConnected->Include(const_cast<CColRef *>(pcrLeft));
	}
	else if (pcrsCandidate->FMember(pcrRight) &&
			 pcrsJoined->FMember(pcrLeft))
	{
		pcrsConnected->Include(const_cast<CColRef *>(pcrRight));
	}
}

BOOL FExpressionUniqueOnAttrs(CMemoryPool *mp, CExpression *pexpr,
							  const CColRefSet *pcrsAttrs);

BOOL
FBinaryJoinPreservesUniqueAttrs(CMemoryPool *mp, CExpression *pexprJoin,
								const CColRefSet *pcrsAttrs,
								BOOL fAllowRightAnchor)
{
	if (3 != pexprJoin->Arity())
	{
		return false;
	}

	for (ULONG ulAnchor = 0; ulAnchor < 2; ulAnchor++)
	{
		if (1 == ulAnchor && !fAllowRightAnchor)
		{
			continue;
		}
		CExpression *pexprAnchor = (*pexprJoin)[ulAnchor];
		CExpression *pexprOther = (*pexprJoin)[1 - ulAnchor];
		CColRefSet *pcrsAnchorAttrs = GPOS_NEW(mp) CColRefSet(mp);
		pcrsAnchorAttrs->Include(pcrsAttrs);
		pcrsAnchorAttrs->Intersection(pexprAnchor->DeriveOutputColumns());
		const BOOL fAnchorUnique = 0 < pcrsAnchorAttrs->Size() &&
			FExpressionUniqueOnAttrs(mp, pexprAnchor, pcrsAnchorAttrs);
		pcrsAnchorAttrs->Release();
		if (!fAnchorUnique)
		{
			continue;
		}

		CColRefSet *pcrsJoinCols = GPOS_NEW(mp) CColRefSet(mp);
		CollectConnectedColumns((*pexprJoin)[2],
							pexprOther->DeriveOutputColumns(),
							pexprAnchor->DeriveOutputColumns(), pcrsJoinCols);
		BOOL fOtherUnique =
			FExpressionUniqueOnAttrs(mp, pexprOther, pcrsJoinCols);
		pcrsJoinCols->Release();
		if (fOtherUnique)
		{
			return true;
		}
	}
	return false;
}

BOOL
FExpressionUniqueOnAttrs(CMemoryPool *mp, CExpression *pexpr,
							 const CColRefSet *pcrsAttrs)
{
	if (!pexpr->DeriveOutputColumns()->ContainsAll(pcrsAttrs))
	{
		return false;
	}
	CExpression *pexprKeySource = pexpr;
	while (COperator::EopLogicalSelect == pexprKeySource->Pop()->Eopid() &&
		   2 == pexprKeySource->Arity())
	{
		pexprKeySource = (*pexprKeySource)[0];
	}

	BOOL unique = false;
	switch (pexprKeySource->Pop()->Eopid())
	{
		case COperator::EopLogicalInnerJoin:
			unique = FBinaryJoinPreservesUniqueAttrs(
				mp, pexprKeySource, pcrsAttrs, true /*fAllowRightAnchor*/);
			break;
		case COperator::EopLogicalLeftOuterJoin:
			unique = FBinaryJoinPreservesUniqueAttrs(
				mp, pexprKeySource, pcrsAttrs, false /*fAllowRightAnchor*/);
			break;
		default:
		{
			CKeyCollection *pkc = pexprKeySource->DeriveKeyCollection();
			unique = nullptr != pkc &&
				FAttrsAndFixedColumnsCoverKey(mp, pexpr, pcrsAttrs, pkc);
			break;
		}
	}

	// Avoid deriving constraints when a key already proves uniqueness. Otherwise
	// a logical bound of one makes any output vector (including empty) a key.
	return unique || pexpr->DeriveMaxCard() <= CMaxCard(1);
}
}  // namespace

CColRefArray *
CDSLColumnDomain::PdrgpcrKey(CMemoryPool *mp, CExpression *relation)
{
	if (nullptr == relation)
		return nullptr;
	const auto *keys = relation->DeriveKeyCollection();
	if (nullptr != keys && 0 < keys->Keys())
	{
		// Empty grouping sets can expose an empty key; hashing requires at least one column.
		CAutoRef<CColRefSet> empty(GPOS_NEW(mp) CColRefSet(mp));
		auto *key = keys->FKey(empty.Value()) ? GPOS_NEW(mp) CColRefArray(mp)
											 : keys->PdrgpcrHashableKey(mp);
		if (nullptr == key)
			key = keys->PdrgpcrKey(mp);
		CAutoRef<CColRefSet> columns(GPOS_NEW(mp) CColRefSet(mp, key));
		if (FExpressionUniqueOnAttrs(mp, relation, columns.Value()))
			return key;
		key->Release();
	}
	if (relation->DeriveMaxCard() <= CMaxCard(1))
		return GPOS_NEW(mp) CColRefArray(mp);
	// Join and fixed-column evidence can establish a key absent from the collection.
	auto *outputs = relation->DeriveOutputColumns();
	return FExpressionUniqueOnAttrs(mp, relation, outputs) ? outputs->Pdrgpcr(mp) : nullptr;
}

BOOL
CDSLConstraintChecker::FCheckCorrelationEquality(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size() ||
		EdslsymPred != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}

	return FCorrelationEqualityHolds(
		m_mp, pmodel->PexprPred((*pdrgpsym)[0]),
		pmodel->PdrgpcrAttrs((*pdrgpsym)[1]),
		pmodel->PdrgpcrAttrs((*pdrgpsym)[2]));
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckUnique
//
//	@doc:
//		Unique(t,a): the columns bound to <a> form a key of the subtree bound to
//		<t>. Uses the derived key collection (a superset key is acceptable — a
//		non-exact match, since the DSL asserts "these columns are unique", not
//		"these are exactly the key").
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckUnique(const CDSLConstraint *pcon,
									const CDSLModel *pmodel) const
{
	CExpression *table = nullptr;
	CColRefArray *columns = nullptr;
	if (!FBoundTableAttrs(pcon, pmodel, &table, &columns))
		return false;
	CAutoRef<CColRefSet> attrs(GPOS_NEW(m_mp) CColRefSet(m_mp));
	attrs->Include(columns);
	return FExpressionUniqueOnAttrs(m_mp, table, attrs.Value());
}

BOOL
CDSLConstraintChecker::FCheckMinimalGrouping(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymSchema != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}

	const auto *schema = (*pdrgpsym)[1];
	auto *group = pmodel->PexprAggBinding(schema);
	if (nullptr == group)
		group = pmodel->PexprVirtualIdentityProj(schema);
	CAutoRef<CColRefArray> keys(dslproperties::PdrgpcrMinimalGrouping(
		m_mp, group, dynamic_cast<CColRefArray *>(pmodel->PvalLookup((*pdrgpsym)[0]))));
	return nullptr != keys.Value();
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckNotNull
//
//	@doc:
//		NotNull(t,a): every column bound to <a> is non-nullable in the subtree
//		bound to <t> (derived not-null columns contain all of <a>).
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckNotNull(const CDSLConstraint *pcon,
									 const CDSLModel *pmodel) const
{
	CExpression *table = nullptr;
	CColRefArray *columns = nullptr;
	if (!FBoundTableAttrs(pcon, pmodel, &table, &columns))
		return false;
	for (ULONG i = 0; i < columns->Size(); ++i)
		if (!dslproperties::FExpressionProvesNotNull(m_mp, table, (*columns)[i]))
			return false;
	return true;
}

BOOL
CDSLConstraintChecker::FCorrelationEqualityConjunct(const CDSLRule *rule,
	const CDSLConstraint *constraint, const CDSLSymbol *symbol,
	CExpression *expression, const CDSLModel *model) const
{
	if (!rule->FUsesTypedBindings()) return false;
	const CColRef *left, *right;
	if (!FEqualityColumns(expression, left, right)) return false;
	CDSLModel *trial = GPOS_NEW(m_mp) CDSLModel(m_mp);
	CDSLInstantiator materializer(m_mp);
	const auto *symbols = constraint->Pdrgpsym();
	const BOOL matches = model->FCopyExpressionBindingsTo(trial) &&
		trial->FBind(symbol, expression) &&
		materializer.FResolveConstraintInputs(rule, constraint, trial) &&
		FCorrelationEqualityHolds(m_mp, expression,
			trial->PdrgpcrAttrs((*symbols)[1]), trial->PdrgpcrAttrs((*symbols)[2]), false);
	trial->Release();
	return matches;
}
