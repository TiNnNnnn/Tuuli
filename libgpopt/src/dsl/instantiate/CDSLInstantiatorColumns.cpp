//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLInstantiatorColumns.cpp
// Column identity, projection remapping and comparison repair shared by builders.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLInstantiator.h"
#include "CDSLInstantiatorUtils.h"

#include "gpopt/base/CColRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarIdent.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace gpopt
{
namespace dslinstantiator
{
CColRefArray *
PdrgpcrLiveOutput(CMemoryPool *mp, CExpression *pexpr)
{
	CColRefArray *pdrgpcr = GPOS_NEW(mp) CColRefArray(mp);
	CColRefSetIter iter(*pexpr->DeriveOutputColumns());
	while (iter.Advance())
	{
		CColRef *pcr = iter.Pcr();
		if (CColRef::EUsed == pcr->GetUsage(true, true))
		{
			pdrgpcr->Append(pcr);
		}
	}
	return pdrgpcr;
}

BOOL
FColSetContainsArray(const CColRefSet *pcrs,
					 const CColRefArray *pdrgpcr)
{
	for (ULONG ul = 0; ul < pdrgpcr->Size(); ul++)
	{
		if (!pcrs->FMember((*pdrgpcr)[ul]))
		{
			return false;
		}
	}
	return true;
}

// Remap predicate dependencies without detaching unchanged subquery inputs
// from Memo. Deep-copying a Global(Local(...)) input loses its xform history
// and lets native splitting add another Local stage on every DSL rewrite.
CExpression *
PexprRemapPredicate(CMemoryPool *mp, CExpression *pexpr,
				   UlongToColRefMap *mapping)
{
	GPOS_CHECK_STACK_SIZE;
	CExpressionArray *children = GPOS_NEW(mp) CExpressionArray(mp);
	BOOL unchanged = true;
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		CExpression *child = PexprRemapPredicate(mp, (*pexpr)[ul], mapping);
		unchanged = unchanged && child == (*pexpr)[ul];
		children->Append(child);
	}
	COperator *pop = pexpr->Pop()->PopCopyWithRemappedColumns(
		mp, mapping, false /*must_exist*/);
	if (unchanged && pop->Matches(pexpr->Pop()))
	{
		pop->Release();
		children->Release();
		pexpr->AddRef();
		return pexpr;
	}
	return GPOS_NEW(mp) CExpression(mp, pop, children);
}

// Re-resolve comparison operators after a column remap changes operand types.
// PexprCopyWithRemappedColumns replaces CScalarIdent nodes but intentionally
// preserves the original CScalarCmp operator mdid, which is invalid for (for
// example) an int4 join key remapped to an int8 key. CUtils selects the target
// comparison operator and inserts casts using the active metadata accessor.
CExpression *
PexprRebuildComparisons(CMemoryPool *mp, CExpression *pexpr)
{
	// An unchanged relational input retained by PexprRemapPredicate already
	// has valid operators. Keep its Memo identity during type repair as well.
	if (nullptr != pexpr->Pgexpr())
	{
		pexpr->AddRef();
		return pexpr;
	}
	if (COperator::EopScalarCmp == pexpr->Pop()->Eopid())
	{
		if (2 != pexpr->Arity())
		{
			return nullptr;
		}
		const IMDType::ECmpType ecmpt =
			CScalarCmp::PopConvert(pexpr->Pop())->ParseCmpType();
		if (IMDType::EcmptOther <= ecmpt)
		{
			return nullptr;
		}
		CExpression *pexprLeft = PexprRebuildComparisons(mp, (*pexpr)[0]);
		if (nullptr == pexprLeft)
		{
			return nullptr;
		}
		CExpression *pexprRight = PexprRebuildComparisons(mp, (*pexpr)[1]);
		if (nullptr == pexprRight)
		{
			pexprLeft->Release();
			return nullptr;
		}
		return CUtils::PexprScalarCmp(mp, pexprLeft, pexprRight, ecmpt);
	}

	CExpressionArray *pdrgpexprChildren =
		GPOS_NEW(mp) CExpressionArray(mp);
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		CExpression *pexprChild =
			PexprRebuildComparisons(mp, (*pexpr)[ul]);
		if (nullptr == pexprChild)
		{
			pdrgpexprChildren->Release();
			return nullptr;
		}
		pdrgpexprChildren->Append(pexprChild);
	}
	pexpr->Pop()->AddRef();
	return GPOS_NEW(mp) CExpression(mp, pexpr->Pop(), pdrgpexprChildren);
}
}  // namespace dslinstantiator
}  // namespace gpopt

CColRef *
CDSLInstantiator::PcrMapToTarget(const CDSLOp *popTarget,
								 CExpression *pexprTarget,
								 CColRef *pcrSource,
								 const CDSLModel *pmodel) const
{
	CColRefSet *output = pexprTarget->DeriveOutputColumns();
	if (output->FMember(pcrSource))
	{
		return pcrSource;
	}

	if (EdslopInput == popTarget->Edslop())
	{
		auto input_map = m_input_col_maps.find(popTarget);
		if (input_map != m_input_col_maps.end())
		{
			ULONG ulSourceId = pcrSource->Id();
			CColRef *pcrMapped = input_map->second->Find(&ulSourceId);
			if (nullptr != pcrMapped)
			{
				return pcrMapped;
			}
		}
		const CDSLSymbol *psymTable =
			PsymResolve((*popTarget->Pdrgpsym())[0]);
		CExpression *pexprSource = pmodel->PexprTable(psymTable);
		CColRefArray *pdrgpcrSource =
			pexprSource->DeriveOutputColumns()->Pdrgpcr(m_mp);
		CColRefArray *pdrgpcrTarget =
			pexprTarget->DeriveOutputColumns()->Pdrgpcr(m_mp);
		CColRef *pcrMapped = nullptr;
		if (pdrgpcrSource->Size() == pdrgpcrTarget->Size())
		{
			for (ULONG ul = 0; ul < pdrgpcrSource->Size(); ul++)
			{
				if ((*pdrgpcrSource)[ul] == pcrSource)
				{
					pcrMapped = (*pdrgpcrTarget)[ul];
					break;
				}
			}
		}
		pdrgpcrTarget->Release();
		pdrgpcrSource->Release();
		if (nullptr != pcrMapped)
		{
			return pcrMapped;
		}
	}

	for (ULONG ul = 0;
		 ul < popTarget->UlChildren() && ul < pexprTarget->Arity(); ul++)
	{
		CColRef *pcrMapped = PcrMapToTarget(
			(*popTarget)[ul], (*pexprTarget)[ul], pcrSource, pmodel);
		// A child can still own columns removed by this node (for example
		// grouping keys omit part of a SetOp row). Do not export those columns
		// to a parent predicate or positional SetOp map.
		if (nullptr != pcrMapped && output->FMember(pcrMapped))
		{
			return pcrMapped;
		}
	}

	// A source SetOp output column denotes the column at the same position in
	// every input. Follow that positional edge and ask which candidate is
	// produced by this target subtree. Skip identity edges (the first input is
	// commonly also the output identity) to avoid a trivial recursion cycle.
	CExpressionArray *pdrgpexprBindings = pmodel->PdrgpexprUnionBindings();
	for (ULONG ulBinding = 0;
		 nullptr != pdrgpexprBindings &&
		 ulBinding < pdrgpexprBindings->Size();
		 ulBinding++)
	{
		CLogicalSetOp *popSet = CLogicalSetOp::PopConvert(
			(*pdrgpexprBindings)[ulBinding]->Pop());
		CColRefArray *pdrgpcrOutput = popSet->PdrgpcrOutput();
		ULONG ulPos = pdrgpcrOutput->Size();
		for (ULONG ul = 0; ul < pdrgpcrOutput->Size(); ul++)
		{
			if ((*pdrgpcrOutput)[ul] == pcrSource)
			{
				ulPos = ul;
				break;
			}
		}
		if (ulPos == pdrgpcrOutput->Size())
		{
			continue;
		}
		CColRef2dArray *pdrgpdrgpcrInput = popSet->PdrgpdrgpcrInput();
		for (ULONG ulInput = 0; ulInput < pdrgpdrgpcrInput->Size();
			 ulInput++)
		{
			CColRefArray *pdrgpcrInput = (*pdrgpdrgpcrInput)[ulInput];
			if (ulPos >= pdrgpcrInput->Size() ||
				(*pdrgpcrInput)[ulPos] == pcrSource)
			{
				continue;
			}
			CColRef *pcrMapped = PcrMapToTarget(
				popTarget, pexprTarget, (*pdrgpcrInput)[ulPos], pmodel);
			if (nullptr != pcrMapped)
			{
				return pcrMapped;
			}
		}
	}
	return nullptr;
}

CColRefArray *
CDSLInstantiator::PdrgpcrMapToTarget(
	const CDSLOp *popTarget, CExpression *pexprTarget,
	const CColRefArray *pdrgpcrSource, const CDSLModel *pmodel,
	const CColRefSet *parameters) const
{
	CColRefArray *pdrgpcrMapped = GPOS_NEW(m_mp) CColRefArray(m_mp);
	for (ULONG ul = 0; ul < pdrgpcrSource->Size(); ul++)
	{
		CColRef *pcrMapped = nullptr != parameters &&
			parameters->FMember((*pdrgpcrSource)[ul]) ? (*pdrgpcrSource)[ul] :
			PcrMapToTarget(popTarget, pexprTarget, (*pdrgpcrSource)[ul], pmodel);
		if (nullptr == pcrMapped ||
			!(*pdrgpcrSource)[ul]->RetrieveType()->MDId()->Equals(
				pcrMapped->RetrieveType()->MDId()))
		{
			pdrgpcrMapped->Release();
			return nullptr;
		}
		pdrgpcrMapped->Append(pcrMapped);
	}
	return pdrgpcrMapped;
}

CExpression *
CDSLInstantiator::PexprRemapPredicateToChildren(
	const CDSLOp *popLeft, CExpression *pexprLeft,
	const CDSLOp *popRight, CExpression *pexprRight,
	CExpression *pexprSourcePred, const CDSLModel *pmodel,
	const CColRefSet *parameters) const
{
	if (nullptr == pexprSourcePred ||
		(nullptr != parameters &&
		 (!parameters->IsDisjoint(pexprLeft->DeriveOutputColumns()) ||
		  !parameters->IsDisjoint(pexprRight->DeriveOutputColumns()))))
	{
		return nullptr;
	}

	UlongToColRefMap *phmPred = GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
	CColRefArray *pdrgpcrUsed =
		pexprSourcePred->DeriveUsedColumns()->Pdrgpcr(m_mp);
	BOOL fRemapPred = false;
	for (ULONG ul = 0; ul < pdrgpcrUsed->Size(); ul++)
	{
		CColRef *pcrSource = (*pdrgpcrUsed)[ul];
		if (pexprLeft->DeriveOutputColumns()->FMember(pcrSource) ||
			pexprRight->DeriveOutputColumns()->FMember(pcrSource) ||
			(nullptr != parameters && parameters->FMember(pcrSource)))
		{
			continue;
		}
		CColRef *pcrLeft =
			PcrMapToTarget(popLeft, pexprLeft, pcrSource, pmodel);
		CColRef *pcrRight =
			PcrMapToTarget(popRight, pexprRight, pcrSource, pmodel);
		if ((nullptr == pcrLeft) == (nullptr == pcrRight))
		{
			pdrgpcrUsed->Release();
			phmPred->Release();
			return nullptr;
		}
		CColRef *pcrTarget = nullptr != pcrLeft ? pcrLeft : pcrRight;
		BOOL fInserted GPOS_ASSERTS_ONLY = phmPred->Insert(
			GPOS_NEW(m_mp) ULONG(pcrSource->Id()), pcrTarget);
		GPOS_ASSERT(fInserted);
		fRemapPred = true;
	}
	pdrgpcrUsed->Release();

	CExpression *pexprTargetPred = nullptr;
	if (fRemapPred)
	{
		CExpression *pexprCopied =
			PexprRemapPredicate(m_mp, pexprSourcePred, phmPred);
		pexprTargetPred = PexprRebuildComparisons(m_mp, pexprCopied);
		pexprCopied->Release();
	}
	else
	{
		pexprSourcePred->AddRef();
		pexprTargetPred = pexprSourcePred;
	}
	phmPred->Release();

	CColRefSet *pcrsAvailable = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsAvailable->Union(pexprLeft->DeriveOutputColumns());
	pcrsAvailable->Union(pexprRight->DeriveOutputColumns());
	if (nullptr != parameters) pcrsAvailable->Union(parameters);
	const BOOL fAvailable = nullptr != pexprTargetPred &&
		pcrsAvailable->ContainsAll(pexprTargetPred->DeriveUsedColumns());
	pcrsAvailable->Release();
	if (!fAvailable)
	{
		CRefCount::SafeRelease(pexprTargetPred);
		return nullptr;
	}
	return pexprTargetPred;
}
