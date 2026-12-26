//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLMatchView.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"

#include "gpopt/base/CKeyCollection.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/COrderSpec.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/mdcache/CMDAccessorUtils.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalFullOuterJoin.h"
#include "gpopt/operators/CLogicalLeftOuterJoin.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CLogicalUnion.h"
#include "gpopt/operators/CLogicalUnionAll.h"
#include "gpopt/operators/CNormalizer.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarSubqueryQuantified.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubqueryAny.h"
#include "gpopt/xforms/CSubqueryHandler.h"
#include "naucrates/md/IMDScalarOp.h"
#include "naucrates/md/IMDType.h"

using namespace gpopt;

CExpression *
CDSLMatchView::PexprQuantifiedComparison(CMemoryPool *mp,
									  CExpression *pexprSubquery)
{
	CScalarSubqueryQuantified *popQuantified =
		CScalarSubqueryQuantified::PopConvert(pexprSubquery->Pop());
	CExpression *pexprOuterScalar = (*pexprSubquery)[1];
	pexprOuterScalar->AddRef();
	IMDId *pmdidOp = popQuantified->MdIdOp();
	pmdidOp->AddRef();
	return CUtils::PexprScalarCmp(mp, pexprOuterScalar,
								 popQuantified->Pcr(),
								 *popQuantified->PstrOp(), pmdidOp);
}

BOOL
CDSLMatchView::FQuantifiedScope(CExpression *query, const CColRef *output, CExpression *argument)
{
	return FSelectedSubqueryInput(query, output) && FScalarValue(argument) &&
		argument->DeriveUsedColumns()->IsDisjoint(query->DeriveOutputColumns());
}

BOOL
CDSLMatchView::FCompareOperator(IMDId *comparison)
{
	return IMDId::IsValid(comparison) && comparison->MdidType() == IMDId::EmdidGeneral &&
		(CPredicateUtils::FBuiltInComparisonIsVeryStrict(comparison) ||
		 dslproperties::FMixedWidthIntegerComparison(comparison));
}

BOOL
CDSLMatchView::FQuantifiedInputs(const CExpression *source, CExpression *query,
	const CExpressionArray *arguments, const CColRef *output)
{
	if (nullptr == source || nullptr == query || nullptr == arguments || nullptr == output ||
		(COperator::EopScalarCmp != source->Pop()->Eopid() &&
		 COperator::EopScalarSubqueryAny != source->Pop()->Eopid() &&
		 COperator::EopScalarSubqueryAll != source->Pop()->Eopid()) ||
		2 != source->Arity() || 1 != arguments->Size() || !query->Pop()->FLogical() ||
		!FScalarValue((*source)[1]) || !FScalarValue((*arguments)[0]))
		return false;
	const BOOL scalar = COperator::EopScalarCmp == source->Pop()->Eopid();
	if (scalar && !FScalarValue((*source)[0])) return false;
	const auto *before = CScalar::PopConvert((*source)[scalar ? 0 : 1]->Pop());
	const auto *after = CScalar::PopConvert((*arguments)[0]->Pop());
	const auto *quantified = scalar ? nullptr : CScalarSubqueryQuantified::PopConvert(source->Pop());
	const auto *right = scalar ? CScalar::PopConvert((*source)[1]->Pop()) : nullptr;
	const IMDId *right_type = scalar ? right->MdidType() : quantified->Pcr()->RetrieveType()->MDId();
	const INT right_modifier = scalar ? ScalarValueTypeModifier((*source)[1]) : quantified->Pcr()->TypeModifier();
	IMDId *comparison = scalar ? CScalarCmp::PopConvert(source->Pop())->MdIdOp() : quantified->MdIdOp();
	// The head fixes the comparison's input types, not a column identity.
	// Selection is an explicit ATTRS operand; never infer a first column.
	return before->MdidType()->Equals(after->MdidType()) &&
		ScalarValueTypeModifier((*source)[scalar ? 0 : 1]) == ScalarValueTypeModifier((*arguments)[0]) &&
		right_type->Equals(output->RetrieveType()->MDId()) &&
		right_modifier == output->TypeModifier() &&
		FCompareOperator(comparison) &&
		FSelectedSubqueryInput(query, output) &&
		// Quantified carrier adaptation needs this demand contract. An opaque
		// scalar Subquery capture/rebuild keeps the entire input and does not.
		dslproperties::FQueryDemandInsensitive(query) &&
		dslproperties::FQueryDemandInsensitive((*arguments)[0]);
}

namespace
{
void
CountSubqueryKinds(CExpression *pexpr, ULONG *pulScalar,
				   ULONG *pulOtherSubquery)
{
	switch (pexpr->Pop()->Eopid())
	{
		case COperator::EopScalarSubquery:
			(*pulScalar)++;
			break;
		case COperator::EopScalarSubqueryExists:
		case COperator::EopScalarSubqueryNotExists:
		case COperator::EopScalarSubqueryAny:
		case COperator::EopScalarSubqueryAll:
			(*pulOtherSubquery)++;
			break;
		default:
			break;
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		CountSubqueryKinds((*pexpr)[ul], pulScalar, pulOtherSubquery);
	}
}
}  // namespace

CExpression *
CDSLMatchView::PexprDedupInput(CExpression *pexprDedup)
{
	GPOS_ASSERT(COperator::EopLogicalGbAgg == pexprDedup->Pop()->Eopid() ||
				COperator::EopLogicalGbAggDeduplicate ==
					pexprDedup->Pop()->Eopid());
	GPOS_ASSERT(2 == pexprDedup->Arity());
	GPOS_ASSERT(0 == (*pexprDedup)[1]->Arity());
	CLogicalGbAgg *popGlobal = CLogicalGbAgg::PopConvert(pexprDedup->Pop());
	GPOS_ASSERT(popGlobal->FGlobal());
	return PexprDedupInput((*pexprDedup)[0], popGlobal->Pdrgpcr());
}

CExpression *
CDSLMatchView::PexprDedupInput(CExpression *pexprInput, const CColRefArray *pdrgpcrGroup)
{
	while (0 < pdrgpcrGroup->Size())
	{
		CExpression *partial = pexprInput;
		// Native eliminating xforms can leave identity carriers between the
		// final and partial dedup stages. They must not hide a Local stage from
		// this logical view and feed it back as a new DSL Input. Only discard
		// the carriers when a compatible pure Local dedup is actually found.
		while (2 == partial->Arity() &&
			((COperator::EopLogicalSelect == partial->Pop()->Eopid() &&
			  CUtils::FScalarConstTrue((*partial)[1])) ||
			 (COperator::EopLogicalProject == partial->Pop()->Eopid() &&
			  COperator::EopScalarProjectList == (*partial)[1]->Pop()->Eopid() &&
			  0 == (*partial)[1]->Arity() &&
			  dslproperties::FScalarTreeProvablyErrorFree((*partial)[1]))))
			partial = (*partial)[0];
		if ((COperator::EopLogicalGbAgg != partial->Pop()->Eopid() &&
			 COperator::EopLogicalGbAggDeduplicate != partial->Pop()->Eopid()) ||
			2 != partial->Arity() || 0 != (*partial)[1]->Arity())
			break;
		CLogicalGbAgg *popLocal = CLogicalGbAgg::PopConvert(partial->Pop());
		if (COperator::EgbaggtypeLocal != popLocal->Egbaggtype() ||
			COperator::EopScalarProjectList != (*partial)[1]->Pop()->Eopid() ||
			!dslproperties::FScalarTreeProvablyErrorFree((*partial)[1]))
		{
			break;
		}
		for (ULONG ul = 0; ul < pdrgpcrGroup->Size(); ul++)
		{
			if (gpos::ulong_max ==
				popLocal->Pdrgpcr()->IndexOf((*pdrgpcrGroup)[ul]))
			{
				return pexprInput;
			}
		}
		if (!dslproperties::FCanDiscardGroupingKeys(COptCtxt::PoctxtFromTLS()->Pmp(),
				partial, pdrgpcrGroup))
			return pexprInput;
		// DISTINCT A (partial DISTINCT B (R)) = DISTINCT A (R), A subset B.
		// Binding Local as Input would let DSL rebuild Global(Local(...)) and
		// native aggregate splitting add another Local on every rewrite cycle.
		pexprInput = (*partial)[0];
	}
	return pexprInput;
}

CExpression *
CDSLMatchView::PexprInverseComparison(CMemoryPool *mp,
									  CExpression *pexprCmp)
{
	if (nullptr == pexprCmp ||
		COperator::EopScalarCmp != pexprCmp->Pop()->Eopid() ||
		2 != pexprCmp->Arity())
	{
		return nullptr;
	}

	CScalarCmp *popCmp = CScalarCmp::PopConvert(pexprCmp->Pop());
	CMDAccessor *pmda = COptCtxt::PoctxtFromTLS()->Pmda();
	IMDId *pmdidInverse =
		pmda->RetrieveScOp(popCmp->MdIdOp())->GetInverseOpMdid();
	if (!IMDId::IsValid(pmdidInverse))
	{
		return nullptr;
	}

	const CWStringConst *pstrInverse =
		pmda->RetrieveScOp(pmdidInverse)->Mdname().GetMDName();
	(*pexprCmp)[0]->AddRef();
	(*pexprCmp)[1]->AddRef();
	pmdidInverse->AddRef();
	return CUtils::PexprScalarCmp(mp, (*pexprCmp)[0], (*pexprCmp)[1],
								 *pstrInverse, pmdidInverse);
}

CExpression *
CDSLMatchView::PexprLowerSubqueries(CMemoryPool *mp,
										  CExpression *pexprUnary,
										  BOOL fEnforceCorrelatedApply,
										  BOOL fScalarOnly)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pexprUnary);

	const COperator::EOperatorId eopid = pexprUnary->Pop()->Eopid();
	if ((COperator::EopLogicalSelect != eopid &&
		 COperator::EopLogicalProject != eopid &&
		 COperator::EopLogicalGbAgg != eopid) ||
		2 != pexprUnary->Arity())
	{
		return nullptr;
	}

	CExpression *pexprScalar = (*pexprUnary)[1];
	ULONG ulScalar = 0;
	ULONG ulOtherSubquery = 0;
	CountSubqueryKinds(pexprScalar, &ulScalar, &ulOtherSubquery);
	if ((fScalarOnly && (0 == ulScalar || 0 != ulOtherSubquery)) ||
		(!fScalarOnly && 0 == ulScalar + ulOtherSubquery))
	{
		return nullptr;
	}

	CExpression *pexprOuter = (*pexprUnary)[0];
	pexprOuter->AddRef();
	CExpression *pexprNewOuter = nullptr;
	CExpression *pexprResidual = nullptr;
	CSubqueryHandler handler(mp, fEnforceCorrelatedApply);
	if (!handler.FProcess(pexprOuter, pexprScalar,
					  CSubqueryHandler::EsqctxtFilter, &pexprNewOuter,
					  &pexprResidual))
	{
		CRefCount::SafeRelease(pexprNewOuter);
		CRefCount::SafeRelease(pexprResidual);
		return nullptr;
	}

	CExpression *pexprLowered = nullptr;
	if (COperator::EopLogicalProject == eopid)
	{
		pexprLowered = CUtils::PexprLogicalProject(
			mp, pexprNewOuter, pexprResidual, false /*fNewComputedCol*/);
	}
	else if (COperator::EopLogicalGbAgg == eopid)
	{
		// Only the children changed. Preserve grouping, minimal keys and all
		// aggregate-stage metadata instead of recreating a default GbAgg.
		pexprUnary->Pop()->AddRef();
		pexprLowered = GPOS_NEW(mp) CExpression(
			mp, pexprUnary->Pop(), pexprNewOuter, pexprResidual);
	}
	else
	{
		pexprLowered =
			CUtils::PexprLogicalSelect(mp, pexprNewOuter, pexprResidual);
	}
	CExpression *pexprNormalized =
		CNormalizer::PexprNormalize(mp, pexprLowered);
	pexprLowered->Release();
	CExpression *pexprCanonical =
		CNormalizer::PexprPullUpProjections(mp, pexprNormalized);
	pexprNormalized->Release();
	return pexprCanonical;
}

CExpression *
CDSLMatchView::PexprUnionAllTail(CMemoryPool *mp, CExpression *pexprSetOp,
								 CColRefArray *aliases)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pexprSetOp);

	const COperator::EOperatorId eopid = pexprSetOp->Pop()->Eopid();
	const ULONG ulArity = pexprSetOp->Arity();
	if ((COperator::EopLogicalUnion != eopid &&
		 COperator::EopLogicalUnionAll != eopid) ||
		2 >= ulArity)
	{
		return nullptr;
	}

	CLogicalSetOp *popSource =
		CLogicalSetOp::PopConvert(pexprSetOp->Pop());
	CColRef2dArray *pdrgpdrgpcrSource = popSource->PdrgpdrgpcrInput();
	if (ulArity != pdrgpdrgpcrSource->Size())
	{
		return nullptr;
	}

	// Repeated reads in one arm may carry different values in later arms.
	CColRefArray *pdrgpcrTailOutput = (*pdrgpdrgpcrSource)[1];
	if (nullptr != aliases)
	{
		if (!CColRef::Equals(aliases, popSource->PdrgpcrOutput()) ||
			aliases->Size() != pdrgpcrTailOutput->Size() || CUtils::FHasDuplicates(aliases))
			return nullptr;
		for (ULONG i = 0; i < aliases->Size(); ++i)
		{
			const auto *from = (*pdrgpcrTailOutput)[i];
			const auto *to = (*aliases)[i];
			if (!from->RetrieveType()->MDId()->Equals(to->RetrieveType()->MDId()) ||
				from->TypeModifier() != to->TypeModifier() ||
				(*pexprSetOp)[1]->DeriveOutputColumns()->FMember(to))
				return nullptr;
		}
		pdrgpcrTailOutput = aliases;
		pdrgpcrTailOutput->AddRef();
	}
	else if (CUtils::FHasDuplicates(pdrgpcrTailOutput))
	{
		pdrgpcrTailOutput = CUtils::PdrgpcrCopy(mp, pdrgpcrTailOutput, true);
	}
	else
	{
		pdrgpcrTailOutput->AddRef();
	}
	CColRef2dArray *pdrgpdrgpcrTail =
		GPOS_NEW(mp) CColRef2dArray(mp, ulArity - 1);
	CExpressionArray *pdrgpexprTail =
		GPOS_NEW(mp) CExpressionArray(mp, ulArity - 1);
	for (ULONG ul = 1; ul < ulArity; ul++)
	{
		CColRefArray *pdrgpcrInput = (*pdrgpdrgpcrSource)[ul];
		CExpression *child = (*pexprSetOp)[ul];
		child->AddRef();
		if (1 == ul && pdrgpcrInput != pdrgpcrTailOutput)
		{
			// UnionAll uses its first child's columns as its own outputs. Give
			// each renamed position its output column on the child itself.
			CExpressionArray *items = GPOS_NEW(mp) CExpressionArray(mp);
			for (ULONG pos = 0; pos < pdrgpcrInput->Size(); pos++)
			{
				items->Append(CUtils::PexprScalarProjectElement(mp,
					(*pdrgpcrTailOutput)[pos],
					CUtils::PexprScalarIdent(mp, (*pdrgpcrInput)[pos])));
			}
			child = CUtils::PexprLogicalProject(mp, child,
				GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items),
				nullptr == aliases);
			pdrgpcrInput = pdrgpcrTailOutput;
		}
		pdrgpcrInput->AddRef();
		pdrgpdrgpcrTail->Append(pdrgpcrInput);
		pdrgpexprTail->Append(child);
	}
	return GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CLogicalUnionAll(
			mp, pdrgpcrTailOutput, pdrgpdrgpcrTail),
		pdrgpexprTail);
}

CExpression *
CDSLMatchView::PexprBinarySetOp(CMemoryPool *mp, CExpression *pexprSetOp)
{
	CExpression *pexprTail = PexprUnionAllTail(mp, pexprSetOp, nullptr);
	if (nullptr == pexprTail)
		return nullptr;

	auto *popSource = CLogicalSetOp::PopConvert(pexprSetOp->Pop());
	auto *pdrgpdrgpcrSource = popSource->PdrgpdrgpcrInput();
	auto *pdrgpcrTailOutput = CLogicalSetOp::PopConvert(pexprTail->Pop())->PdrgpcrOutput();
	const auto eopid = popSource->Eopid();
	CColRef2dArray *pdrgpdrgpcrBinary =
		GPOS_NEW(mp) CColRef2dArray(mp, 2);
	(*pdrgpdrgpcrSource)[0]->AddRef();
	pdrgpdrgpcrBinary->Append((*pdrgpdrgpcrSource)[0]);
	pdrgpcrTailOutput->AddRef();
	pdrgpdrgpcrBinary->Append(pdrgpcrTailOutput);
	popSource->PdrgpcrOutput()->AddRef();
	COperator *popBinary = COperator::EopLogicalUnion == eopid
		? static_cast<COperator *>(GPOS_NEW(mp) CLogicalUnion(
			  mp, popSource->PdrgpcrOutput(), pdrgpdrgpcrBinary))
		: static_cast<COperator *>(GPOS_NEW(mp) CLogicalUnionAll(
			  mp, popSource->PdrgpcrOutput(), pdrgpdrgpcrBinary));
	CExpressionArray *pdrgpexprBinary =
		GPOS_NEW(mp) CExpressionArray(mp, 2);
	(*pexprSetOp)[0]->AddRef();
	pdrgpexprBinary->Append((*pexprSetOp)[0]);
	pdrgpexprBinary->Append(pexprTail);
	return GPOS_NEW(mp) CExpression(mp, popBinary, pdrgpexprBinary);
}

CExpression *
CDSLMatchView::PexprDistinctUnion(CMemoryPool *mp,
								  CExpression *pexprGbAgg)
{
	GPOS_ASSERT(nullptr != mp);
	GPOS_ASSERT(nullptr != pexprGbAgg);

	if (COperator::EopLogicalGbAgg != pexprGbAgg->Pop()->Eopid() ||
		2 != pexprGbAgg->Arity() || 0 != (*pexprGbAgg)[1]->Arity())
	{
		return nullptr;
	}

	CLogicalGbAgg *popGbAgg =
		CLogicalGbAgg::PopConvert(pexprGbAgg->Pop());
	CExpression *pexprUnionAll = (*pexprGbAgg)[0];
	if (COperator::EgbaggtypeGlobal != popGbAgg->Egbaggtype() ||
		nullptr != popGbAgg->PdrgpcrMinimal() ||
		COperator::EopLogicalUnionAll !=
			pexprUnionAll->Pop()->Eopid())
	{
		return nullptr;
	}

	CLogicalSetOp *popUnionAll =
		CLogicalSetOp::PopConvert(pexprUnionAll->Pop());
	CColRefArray *pdrgpcrGrouping = popGbAgg->Pdrgpcr();
	CColRefArray *pdrgpcrOutput = popUnionAll->PdrgpcrOutput();
	CColRef2dArray *pdrgpdrgpcrInput =
		popUnionAll->PdrgpdrgpcrInput();
	if (2 > pexprUnionAll->Arity() ||
		pexprUnionAll->Arity() != pdrgpdrgpcrInput->Size() ||
		0 == pdrgpcrOutput->Size() ||
		pdrgpcrGrouping->Size() != pdrgpcrOutput->Size())
	{
		return nullptr;
	}

	CColRefSet *pcrsGrouping =
		GPOS_NEW(mp) CColRefSet(mp, pdrgpcrGrouping);
	CColRefSet *pcrsOutput = GPOS_NEW(mp) CColRefSet(mp, pdrgpcrOutput);
	const BOOL fFullRow = pcrsGrouping->Equals(pcrsOutput);
	pcrsOutput->Release();
	pcrsGrouping->Release();
	if (!fFullRow)
	{
		return nullptr;
	}

	// Reuse the set-op's positional maps verbatim. They are semantic state and
	// cannot be reconstructed from the unordered aggregate output set.
	pdrgpcrOutput->AddRef();
	pdrgpdrgpcrInput->AddRef();
	CExpressionArray *pdrgpexprChildren =
		GPOS_NEW(mp) CExpressionArray(mp, pexprUnionAll->Arity());
	for (ULONG ul = 0; ul < pexprUnionAll->Arity(); ul++)
	{
		(*pexprUnionAll)[ul]->AddRef();
		pdrgpexprChildren->Append((*pexprUnionAll)[ul]);
	}
	return GPOS_NEW(mp) CExpression(
		mp,
		GPOS_NEW(mp) CLogicalUnion(mp, pdrgpcrOutput,
									pdrgpdrgpcrInput),
		pdrgpexprChildren);
}

BOOL
CDSLMatchView::FAggFuncMatches(CMemoryPool *mp, EDslAggFuncKind kind,
							 const CScalarAggFunc *function)
{
	// DISTINCT remains part of the captured function, not the Agg suffix.
	if (EdslaggfuncUnknown == kind)
		return true;
	if (!function->FGlobal() || function->FSplit())
		return false;
	const CHAR *name = CDSLOpKindTable::SzAggFuncName(kind);
	if (nullptr == name)
		return false;
	CWStringConst expected(mp, name);
	if (function->PstrAggFunc()->Equals(&expected))
		return true;
	if (EdslaggfuncAverage == kind)
	{
		CWStringConst average(mp, "avg");
		return function->PstrAggFunc()->Equals(&average);
	}
	return false;
}

BOOL
CDSLMatchView::FAggregate(CExpression *pexpr, BOOL fAllowHaving,
						  SAggregate *pview)
{
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != pview);

	pview->m_pexprAgg = pexpr;
	pview->m_pexprHaving = nullptr;
	if (fAllowHaving && COperator::EopLogicalSelect == pexpr->Pop()->Eopid() &&
		2 == pexpr->Arity())
	{
		pview->m_pexprAgg = (*pexpr)[0];
		pview->m_pexprHaving = (*pexpr)[1];
	}

	const COperator::EOperatorId eopid =
		pview->m_pexprAgg->Pop()->Eopid();
	return (COperator::EopLogicalGbAgg == eopid ||
			COperator::EopLogicalGbAggDeduplicate == eopid) &&
		   2 == pview->m_pexprAgg->Arity();
}

BOOL
CDSLMatchView::FOrderLimit(CExpression *pexpr, SOrderLimit *pview)
{
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != pview);

	if (COperator::EopLogicalLimit != pexpr->Pop()->Eopid() ||
		3 != pexpr->Arity())
	{
		return false;
	}

	CLogicalLimit *popLimit = CLogicalLimit::PopConvert(pexpr->Pop());
	if (!popLimit->FGlobal() || popLimit->IsTopLimitUnderDMLorCTAS())
	{
		return false;
	}

	pview->m_pexprChild = (*pexpr)[0];
	pview->m_pexprOffset = (*pexpr)[1];
	pview->m_pexprCount = (*pexpr)[2];
	pview->m_pos = popLimit->Pos();
	pview->m_fHasLimit =
		popLimit->FHasCount() || !CUtils::FHasZeroOffset(pexpr);
	return true;
}

EDslSortDir
CDSLMatchView::EdslsortDefault(const COrderSpec *pos)
{
	if (nullptr == pos || pos->IsEmpty())
		return EdslsortNone;

	EDslSortDir direction = EdslsortNone;
	for (ULONG ul = 0; ul < pos->UlSortColumns(); ++ul)
	{
		const CColRef *pcr = pos->Pcr(ul);
		EDslSortDir key_direction = EdslsortNone;
		for (const EDslSortDir candidate : {EdslsortAsc, EdslsortDesc})
		{
			const IMDType::ECmpType cmp = EdslsortAsc == candidate
				? IMDType::EcmptL
				: IMDType::EcmptG;
			const COrderSpec::ENullTreatment nulls = EdslsortAsc == candidate
				? COrderSpec::EntLast
				: COrderSpec::EntFirst;
			IMDId *sort_op = pcr->RetrieveType()->GetMdidForCmpType(cmp);
			if (IMDId::IsValid(sort_op) &&
				sort_op->Equals(pos->GetMdIdSortOp(ul)) && nulls == pos->Ent(ul))
			{
				key_direction = candidate;
				break;
			}
		}
		if (EdslsortNone == key_direction ||
			(EdslsortNone != direction && direction != key_direction))
			return EdslsortNone;
		direction = key_direction;
	}
	return direction;
}

BOOL
CDSLMatchView::FDedupIdentity(CExpression *pexpr,
							CExpression **ppexprDedup,
							CColRefArray **ppdrgpcrGrouping)
{
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != ppexprDedup);
	GPOS_ASSERT(nullptr != ppdrgpcrGrouping);

	if (COperator::EopLogicalSelect != pexpr->Pop()->Eopid() ||
		2 != pexpr->Arity() || !CUtils::FScalarConstTrue((*pexpr)[1]))
	{
		return false;
	}

	CExpression *pexprDedup = (*pexpr)[0];
	if (COperator::EopLogicalGbAgg != pexprDedup->Pop()->Eopid() ||
		2 != pexprDedup->Arity() || 0 != (*pexprDedup)[1]->Arity())
	{
		return false;
	}

	CLogicalGbAgg *popGbAgg =
		CLogicalGbAgg::PopConvert(pexprDedup->Pop());
	if (COperator::EgbaggtypeGlobal != popGbAgg->Egbaggtype() ||
		nullptr != popGbAgg->PdrgpcrMinimal() ||
		nullptr == popGbAgg->Pdrgpcr() || 0 == popGbAgg->Pdrgpcr()->Size())
	{
		return false;
	}

	*ppexprDedup = pexprDedup;
	*ppdrgpcrGrouping = popGbAgg->Pdrgpcr();
	return true;
}

BOOL
CDSLMatchView::FDroppedDedupIdentity(CExpression *pexpr,
								 CExpression **ppexprChild)
{
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != ppexprChild);
	*ppexprChild = nullptr;

	if (COperator::EopLogicalSelect != pexpr->Pop()->Eopid() ||
		2 != pexpr->Arity() || !CUtils::FScalarConstTrue((*pexpr)[1]))
	{
		return false;
	}

	CExpression *pexprChild = (*pexpr)[0];
	CColRefSet *pcrsOutput = pexprChild->DeriveOutputColumns();
	CKeyCollection *pkc = pexprChild->DeriveKeyCollection();
	if (nullptr == pkc || 0 == pcrsOutput->Size() ||
		!pkc->FKey(pcrsOutput, false /*fExactMatch*/))
	{
		return false;
	}

	*ppexprChild = pexprChild;
	return true;
}

CExpression *
CDSLMatchView::PexprPeelOrderLimit(CExpression *pexpr,
								  CExpression **ppexprFirstShell)
{
	GPOS_ASSERT(nullptr != pexpr);
	GPOS_ASSERT(nullptr != ppexprFirstShell);

	*ppexprFirstShell = nullptr;
	while (COperator::EopLogicalLimit == pexpr->Pop()->Eopid() &&
		   3 == pexpr->Arity())
	{
		if (nullptr == *ppexprFirstShell)
		{
			*ppexprFirstShell = pexpr;
		}
		pexpr = (*pexpr)[0];
	}
	return pexpr;
}

BOOL
CDSLMatchView::FNullSafeEqComparableColumns(const CColRefArray *left,
										 const CColRefArray *right)
{
	if (nullptr == left || nullptr == right || 0 == left->Size() ||
		left->Size() != right->Size())
		return false;
	for (ULONG i = 0; i < left->Size(); ++i)
	{
		if (!CMDAccessorUtils::FCmpOrCastedCmpExists(
				(*left)[i]->RetrieveType()->MDId(),
				(*right)[i]->RetrieveType()->MDId(), IMDType::EcmptEq))
			return false;
	}
	return true;
}

BOOL
CDSLMatchView::FNullSafeEqColumns(CMemoryPool *mp, const CExpression *pexpr,
								CColRefArray **left, CColRefArray **right)
{
	GPOS_ASSERT(nullptr != pexpr && nullptr != left && nullptr != right && left != right);
	*left = nullptr;
	*right = nullptr;
	CExpression *expression = const_cast<CExpression *>(pexpr);
	const BOOL conjunction = CPredicateUtils::FAnd(expression);
	const ULONG count = conjunction ? expression->Arity() : 1;
	if (conjunction && count < 2)
		return false;
	CColRefArray *lhs = GPOS_NEW(mp) CColRefArray(mp);
	CColRefArray *rhs = GPOS_NEW(mp) CColRefArray(mp);
	BOOL matched = true;
	for (ULONG i = 0; matched && i < count; ++i)
	{
		CExpression *pair = conjunction ? (*expression)[i] : expression;
		matched = CPredicateUtils::FINDFScalarIdents(pair);
		if (!matched)
			break;
		const CColRef *l = CScalarIdent::PopConvert((*(*pair)[0])[0]->Pop())->Pcr();
		const CColRef *r = CScalarIdent::PopConvert((*(*pair)[0])[1]->Pop())->Pcr();
		// A column-only template cannot represent casts or custom comparison
		// operators. Require an exact round trip through the native constructor.
		matched = l->RetrieveType()->MDId()->Equals(r->RetrieveType()->MDId()) &&
			IMDId::IsValid(l->RetrieveType()->GetMdidForCmpType(IMDType::EcmptEq));
		if (!matched)
			break;
		CExpression *expected = CUtils::PexprINDF(mp, l, r);
		matched = pair->Matches(expected);
		expected->Release();
		lhs->Append(const_cast<CColRef *>(l));
		rhs->Append(const_cast<CColRef *>(r));
	}
	if (!matched)
	{
		lhs->Release();
		rhs->Release();
		return false;
	}
	*left = lhs;
	*right = rhs;
	return true;
}

BOOL
CDSLMatchView::FDirectExists(CExpression *pexpr)
{
	return nullptr != pexpr &&
		   COperator::EopScalarSubqueryExists == pexpr->Pop()->Eopid() &&
		   1 == pexpr->Arity();
}

BOOL
CDSLMatchView::FSingleValueOutput(CExpression *expression, const CColRef *column)
{
	CColRefSet *output = expression->DeriveOutputColumns();
	if (!output->FMember(column))
		return false;
	CColRefSetIter iter(*output);
	while (iter.Advance())
	{
		CColRef *other = iter.Pcr();
		if (other != column && !other->IsSystemCol())
			return false;
	}
	return true;
}

BOOL
CDSLMatchView::FPlainEqAny(CExpression *pexpr)
{
	return nullptr != pexpr &&
		   COperator::EopScalarSubqueryAny == pexpr->Pop()->Eopid() &&
		   2 == pexpr->Arity() &&
		   FQuantifiedScope((*pexpr)[0], CScalarSubqueryAny::PopConvert(pexpr->Pop())->Pcr(), (*pexpr)[1]) &&
		   IMDType::EcmptEq == CUtils::ParseCmpType(
				CScalarSubqueryAny::PopConvert(pexpr->Pop())->MdIdOp());
}

CExpression *
CDSLMatchView::PexprSingleColumnProject(CMemoryPool *mp,
	CExpression *expression, const CColRef *column)
{
	CColRefArray *columns = GPOS_NEW(mp) CColRefArray(mp);
	columns->Append(const_cast<CColRef *>(column));
	CExpression *project = PexprColumnProject(mp, expression, columns);
	columns->Release();
	return project;
}

CExpression *
CDSLMatchView::PexprColumnProject(CMemoryPool *mp,
	CExpression *expression, const CColRefArray *columns)
{
	BOOL exact = COperator::EopLogicalProject == expression->Pop()->Eopid() &&
		2 == expression->Arity() &&
		COperator::EopScalarProjectList == (*expression)[1]->Pop()->Eopid() &&
		columns->Size() == (*expression)[1]->Arity();
	for (ULONG i = 0; i < columns->Size(); ++i)
	{
		if (!expression->DeriveOutputColumns()->FMember((*columns)[i]))
			return nullptr;
		exact = exact && CScalarProjectElement::PopConvert(
			(*(*expression)[1])[i]->Pop())->Pcr() == (*columns)[i];
	}
	if (exact)
	{
		expression->AddRef();
		return expression;
	}
	// A pass-through SQL SELECT may exist only in subquery metadata. Expose
	// that projection without confusing its value with the child's full schema.
	CExpressionArray *elements = GPOS_NEW(mp) CExpressionArray(mp);
	for (ULONG i = 0; i < columns->Size(); ++i)
		elements->Append(CUtils::PexprScalarProjectElement(mp,
			(*columns)[i], CUtils::PexprScalarIdent(mp, (*columns)[i])));
	CExpression *list = GPOS_NEW(mp) CExpression(mp,
		GPOS_NEW(mp) CScalarProjectList(mp), elements);
	expression->AddRef();
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp), expression, list);
}

// EOF
