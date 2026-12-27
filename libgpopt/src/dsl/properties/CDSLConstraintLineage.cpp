// Column ownership and relational coverage for equality and reference constraints.
#include "gpopt/dsl/CDSLConstraintChecker.h"

#include <unordered_map>

#include "gpos/common/CAutoRef.h"
#include "gpos/error/CException.h"
#include "gpopt/base/CColRefTable.h"
#include "gpopt/base/CConstraintInterval.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CPropConstraint.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/mdcache/CMDAccessor.h"
#include "gpopt/metadata/CTableDescriptor.h"
#include "gpopt/operators/CLogicalBitmapTableGet.h"
#include "gpopt/operators/CLogicalDynamicGetBase.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGet.h"
#include "gpopt/operators/CLogicalIndexGet.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "naucrates/exception.h"
#include "naucrates/md/CMDForeignKey.h"
#include "naucrates/md/IMDRelation.h"

using namespace gpopt;

namespace
{
const CColRef *
PcrIdentityInputInProjects(const CDSLRule *prule, const CDSLOp *pop,
						   const CDSLModel *pmodel,
						   const CColRef *pcrOutput)
{
	BOOL fSafeProject = false;
	if (EdslopProj == pop->Edslop() && !pop->FDistinct() &&
		nullptr != pop->Pdrgpsym() && 2 == pop->Pdrgpsym()->Size())
	{
		const CDSLSymbol *psymAttrs = (*pop->Pdrgpsym())[0];
		BOOL fErrorFree = false;
		BOOL fDeterministic = false;
		CDSLConstraintArray *pdrgpcon = prule->Pdrgpcon();
		for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
		{
			const CDSLConstraint *pcon = (*pdrgpcon)[ul];
			if (1 != pcon->Pdrgpsym()->Size() ||
				(*pcon->Pdrgpsym())[0] != psymAttrs)
			{
				continue;
			}
			fErrorFree = fErrorFree || EdslconErrorFree == pcon->Edslcon();
			fDeterministic =
				fDeterministic || EdslconDeterministic == pcon->Edslcon();
		}
		fSafeProject = fErrorFree && fDeterministic;
	}
	if (fSafeProject)
	{
		CExpression *pexprList =
			pmodel->PexprProjList((*pop->Pdrgpsym())[1]);
		if (nullptr != pexprList &&
			COperator::EopScalarProjectList == pexprList->Pop()->Eopid())
		{
			for (ULONG ul = 0; ul < pexprList->Arity(); ul++)
			{
				CExpression *pexprElem = (*pexprList)[ul];
				if (COperator::EopScalarProjectElement !=
						pexprElem->Pop()->Eopid() ||
					1 != pexprElem->Arity() ||
					CScalarProjectElement::PopConvert(pexprElem->Pop())->Pcr() !=
						pcrOutput ||
					COperator::EopScalarIdent !=
						(*pexprElem)[0]->Pop()->Eopid())
				{
					continue;
				}
				return CScalarIdent::PopConvert((*pexprElem)[0]->Pop())->Pcr();
			}
		}
	}
	for (ULONG ul = 0; ul < pop->UlChildren(); ul++)
	{
		const CColRef *pcrInput =
			PcrIdentityInputInProjects(prule, (*pop)[ul], pmodel, pcrOutput);
		if (nullptr != pcrInput)
		{
			return pcrInput;
		}
	}
	return nullptr;
}

const CColRef *
PcrResolveIdentityLineage(const CDSLRule *prule, const CDSLModel *pmodel,
						  const CColRef *pcr)
{
	const CColRef *pcrCurrent = pcr;
	// A source fragment cannot contain an unbounded Project chain. The explicit
	// cap is defensive against malformed self-referential project elements.
	for (ULONG ul = 0; ul < 64; ul++)
	{
		const CColRef *pcrNext = PcrIdentityInputInProjects(
			prule, prule->PfragSrc()->PopRoot(), pmodel, pcrCurrent);
		if (nullptr == pcrNext || pcrNext == pcrCurrent)
		{
			break;
		}
		pcrCurrent = pcrNext;
	}
	return pcrCurrent;
}

CTableDescriptor *
PtabdescBaseAccess(CExpression *pexpr)
{
	if (nullptr == pexpr)
	{
		return nullptr;
	}

	switch (pexpr->Pop()->Eopid())
	{
		case COperator::EopLogicalGet:
		case COperator::EopLogicalForeignGet:
		case COperator::EopLogicalIndexGet:
		case COperator::EopLogicalIndexOnlyGet:
		case COperator::EopLogicalBitmapTableGet:
		case COperator::EopLogicalDynamicGet:
		case COperator::EopLogicalDynamicForeignGet:
		case COperator::EopLogicalDynamicIndexGet:
		case COperator::EopLogicalDynamicIndexOnlyGet:
		case COperator::EopLogicalDynamicBitmapTableGet:
			return CLogical::PtabdescFromTableGet(pexpr->Pop());
		default:
			return nullptr;
	}
}

CColRefArray *
PdrgpcrBaseAccess(CExpression *pexpr)
{
	// Use declared scan columns, not usage-pruned derived output: two aliases
	// can use different columns while still denoting the same base tuples.
	COperator *op = pexpr->Pop();
	if (auto *get = dynamic_cast<CLogicalGet *>(op)) return get->PdrgpcrOutput();
	if (auto *get = dynamic_cast<CLogicalDynamicGetBase *>(op)) return get->PdrgpcrOutput();
	if (auto *get = dynamic_cast<CLogicalIndexGet *>(op)) return get->PdrgpcrOutput();
	if (auto *get = dynamic_cast<CLogicalBitmapTableGet *>(op)) return get->PdrgpcrOutput();
	return nullptr;
}

CExpression *
PexprSingleBaseGet(CExpression *pexpr, BOOL *pfAmbiguous)
{
	if (nullptr == pexpr || *pfAmbiguous)
	{
		return nullptr;
	}
	if (nullptr != PtabdescBaseAccess(pexpr))
	{
		return pexpr;
	}

	CExpression *pexprFound = nullptr;
	for (ULONG ul = 0; ul < pexpr->Arity() && !*pfAmbiguous; ul++)
	{
		CExpression *pexprChild =
			PexprSingleBaseGet((*pexpr)[ul], pfAmbiguous);
		if (nullptr == pexprChild)
		{
			continue;
		}
		if (nullptr != pexprFound && pexprFound != pexprChild)
		{
			*pfAmbiguous = true;
			return nullptr;
		}
		pexprFound = pexprChild;
	}
	return *pfAmbiguous ? nullptr : pexprFound;
}

CExpression *
PexprOwningGetInSubtree(CExpression *pexpr, const CColRef *pcr, BOOL reference = false)
{
	if (nullptr == pexpr)
	{
		return nullptr;
	}
	// A UNION can reuse the first arm's column ID for rows from every arm.
	if (reference && (pexpr->Pop()->Eopid() == COperator::EopLogicalUnion ||
					  pexpr->Pop()->Eopid() == COperator::EopLogicalUnionAll))
		return nullptr;
	if (nullptr != PtabdescBaseAccess(pexpr))
	{
		return pexpr->DeriveOutputColumns()->FMember(pcr) ? pexpr : nullptr;
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		CExpression *pexprGet = PexprOwningGetInSubtree((*pexpr)[ul], pcr, reference);
		if (nullptr != pexprGet)
		{
			return pexprGet;
		}
	}
	return nullptr;
}

CExpression *
PexprOwningGet(const CDSLRule *prule, const CDSLModel *pmodel,
			   const CColRef *pcr)
{
	CDSLSymbolArray *pdrgpsym = prule->PfragSrc()->Pdrgpsym();
	for (ULONG ul = 0; ul < pdrgpsym->Size(); ul++)
	{
		const CDSLSymbol *psym = (*pdrgpsym)[ul];
		if (EdslsymTable != psym->Esymkind())
		{
			continue;
		}
		CExpression *pexpr = pmodel->PexprTable(psym);
		CExpression *pexprGet = PexprOwningGetInSubtree(pexpr, pcr);
		if (nullptr != pexprGet)
		{
			return pexprGet;
		}
	}
	return nullptr;
}

BOOL
FColRefSemanticEqual(const CDSLRule *prule, const CDSLModel *pmodel,
					 const CColRef *pcrFirst, const CColRef *pcrSecond)
{
	pcrFirst = PcrResolveIdentityLineage(prule, pmodel, pcrFirst);
	pcrSecond = PcrResolveIdentityLineage(prule, pmodel, pcrSecond);
	if (pcrFirst == pcrSecond)
	{
		return true;
	}
	if (CColRef::EcrtTable != pcrFirst->Ecrt() ||
		CColRef::EcrtTable != pcrSecond->Ecrt() ||
		CColRefTable::PcrConvert(const_cast<CColRef *>(pcrFirst))->AttrNum() !=
			CColRefTable::PcrConvert(const_cast<CColRef *>(pcrSecond))->AttrNum())
	{
		return false;
	}

	CExpression *pexprFirst = PexprOwningGet(prule, pmodel, pcrFirst);
	CExpression *pexprSecond = PexprOwningGet(prule, pmodel, pcrSecond);
	CTableDescriptor *ptabdescFirst = PtabdescBaseAccess(pexprFirst);
	CTableDescriptor *ptabdescSecond = PtabdescBaseAccess(pexprSecond);
	return nullptr != ptabdescFirst && nullptr != ptabdescSecond &&
		   ptabdescFirst->MDId()->Equals(ptabdescSecond->MDId());
}

BOOL
FColArraysSemanticEqual(const CDSLRule *prule, const CDSLModel *pmodel,
						const CColRefArray *pdrgpcrFirst,
						const CColRefArray *pdrgpcrSecond)
{
	if (nullptr == pdrgpcrFirst || nullptr == pdrgpcrSecond ||
		pdrgpcrFirst->Size() != pdrgpcrSecond->Size())
	{
		return false;
	}
	// Native expression certificates share actual column identities. The
	// legacy attribute-function view may equate columns from table aliases,
	// but that does not establish identity in a captured native expression.
	if (prule->FUsesTypedBindings())
		return CColRef::Equals(pdrgpcrFirst, pdrgpcrSecond);
	for (ULONG ul = 0; ul < pdrgpcrFirst->Size(); ul++)
	{
		if (!FColRefSemanticEqual(prule, pmodel, (*pdrgpcrFirst)[ul],
							  (*pdrgpcrSecond)[ul]))
		{
			return false;
		}
	}
	return true;
}
}  // namespace

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckReference
//
//	@doc:
//		Reference(t0,a0,t1,a1): the columns bound to a0 (in the relation bound to
//		t0) reference the columns bound to a1 (in the relation bound to t1) via a
//		foreign key. Symbols are positional: [t0, a0, t1, a1].
//
//		Live-metadata path (M2): resolve t0's bound subtree to its CLogicalGet ->
//		CTableDescriptor -> relation MDId -> IMDRelation, then look for a foreign
//		key whose referenced relation is t1's MDId and whose local/referenced attno
//		pairs equal the bound a0 / a1 pairs. FK metadata is populated only by
//		CMDRelationGPDB from a live relcache; the programmatic test fixture carries
//		none, so on a synthetic relation ForeignKeyCount()==0 and this returns false
//		(a Reference-guarded rule then simply does not fire — no regression).
//---------------------------------------------------------------------------

// collect the (table) attnos of the columns bound to an attrs symbol into pais.
// Returns false if the symbol is unbound or any bound column is not a table
// column (a Reference over computed columns cannot be an FK).
static BOOL
FCollectAttnos(CMemoryPool *mp, const CDSLSymbol *psymAttrs,
			   const CDSLModel *pmodel, IntPtrArray *pais)
{
	CColRefArray *pdrgpcr = pmodel->PdrgpcrAttrs(psymAttrs);
	if (nullptr == pdrgpcr || 0 == pdrgpcr->Size())
	{
		return false;
	}
	const ULONG ulCols = pdrgpcr->Size();
	for (ULONG ul = 0; ul < ulCols; ul++)
	{
		CColRef *pcr = (*pdrgpcr)[ul];
		if (CColRef::EcrtTable != pcr->Ecrt())
		{
			return false;
		}
		pais->Append(GPOS_NEW(mp) INT(CColRefTable::PcrConvert(pcr)->AttrNum()));
	}
	return true;
}

// Match an FK's local/referenced pairs against the bound join-key pairs. Pair
// order is irrelevant because conjunct order is irrelevant, but correspondence
// within each pair is essential for composite foreign keys.
static BOOL
FSameAttnoPairs(const IntPtrArray *paisFkLocal,
				const IntPtrArray *paisFkRef,
				const IntPtrArray *paisBoundLocal,
				const IntPtrArray *paisBoundRef)
{
	const ULONG ulKeys = paisFkLocal->Size();
	if (ulKeys != paisFkRef->Size() ||
		ulKeys != paisBoundLocal->Size() ||
		ulKeys != paisBoundRef->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < ulKeys; ul++)
	{
		BOOL fFound = false;
		for (ULONG ulBound = 0; ulBound < ulKeys && !fFound; ulBound++)
		{
			fFound =
				*(*paisFkLocal)[ul] == *(*paisBoundLocal)[ulBound] &&
				*(*paisFkRef)[ul] == *(*paisBoundRef)[ulBound];
		}
		if (!fFound)
		{
			return false;
		}
	}
	return true;
}

// Reference is an inclusion dependency over an ordered column vector.  It is
// reflexive when both sides name the same base relation and the same attnos in
// the same order; unlike FK metadata comparison, a mere set equality is not
// sufficient here because (a,b) and (b,a) need not contain the same tuples.
static BOOL
FSameAttnoSequence(const IntPtrArray *paisFst, const IntPtrArray *paisSnd)
{
	if (paisFst->Size() != paisSnd->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < paisFst->Size(); ul++)
	{
		if (*(*paisFst)[ul] != *(*paisSnd)[ul])
		{
			return false;
		}
	}
	return true;
}

// Resolve the one base Get that owns every column bound to the attrs symbol.
// Unary relational wrappers such as Select, pass-through Project and GbAgg
// retain table CColRefs, so requiring the table symbol itself to be a bare Get
// unnecessarily rejects valid FK proofs. Computed columns, mixed owners and
// columns not present below the bound subtree remain conservatively rejected.
static CExpression *
PexprOwningGetForAttrs(const CDSLSymbol *psymTable,
					   const CDSLSymbol *psymAttrs,
					   const CDSLModel *pmodel)
{
	CExpression *pexpr = pmodel->PexprTable(psymTable);
	CColRefArray *pdrgpcr = pmodel->PdrgpcrAttrs(psymAttrs);
	if (nullptr == pexpr || nullptr == pdrgpcr || 0 == pdrgpcr->Size())
	{
		return nullptr;
	}

	CExpression *pexprOwner = nullptr;
	for (ULONG ul = 0; ul < pdrgpcr->Size(); ul++)
	{
		CColRef *pcr = (*pdrgpcr)[ul];
		if (CColRef::EcrtTable != pcr->Ecrt())
		{
			return nullptr;
		}
		CExpression *pexprCurrent = PexprOwningGetInSubtree(pexpr, pcr, true /*reference*/);
		if (nullptr == pexprCurrent ||
			(nullptr != pexprOwner && pexprOwner != pexprCurrent))
		{
			return nullptr;
		}
		pexprOwner = pexprCurrent;
	}
	return pexprOwner;
}

// The local constraint bounds possible rows. To prove inclusion, each referred
// conjunct must be the exact one-column predicate whose interval we compare.
static BOOL
FReferringDomainCoveredByFilter(CMemoryPool *mp, CExpression *referring,
								const CColRefArray *local, const CColRefArray *referred,
								CExpression *filter)
{
	if (nullptr == referring || nullptr == local || nullptr == referred ||
		nullptr == filter || local->Size() != referred->Size())
		return false;

	CAutoRef<CExpressionArray> conjuncts(CPredicateUtils::PdrgpexprConjuncts(mp, filter));
	for (ULONG i = 0; i < conjuncts->Size(); ++i)
	{
		CExpression *predicate = (*conjuncts.Value())[i];
		CColRefSet *used = predicate->DeriveUsedColumns();
		if (1 != used->Size())
			return false;

		CColRef *column = used->PcrFirst();
		ULONG slot = 0;
		while (slot < referred->Size() && column != (*referred)[slot])
			++slot;
		if (slot == referred->Size())
			return false;
		CColRef *input = (*local)[slot];
		if (!column->RetrieveType()->MDId()->Equals(input->RetrieveType()->MDId()) ||
			column->TypeModifier() != input->TypeModifier() ||
			!CUtils::FConstrainableType(column->RetrieveType()->MDId()))
			return false;

		CAutoRef<CConstraintInterval> interval(
			CConstraintInterval::PciIntervalFromScalarExpr(mp, predicate, column));
		// Derivation may drop unsupported subexpressions. Round-trip the interval
		// to its scalar predicate before using it as a sufficient condition.
		if (nullptr == interval.Value() ||
			!CDSLMatchView::FSameCapturedExpression(predicate, interval->PexprScalar(mp)))
			return false;
		CConstraint *domain = referring->DerivePropertyConstraint()->Pcnstr();
		if (nullptr == domain)
			return false;
		CAutoRef<CConstraint> possible(domain->Pcnstr(mp, input));
		CAutoRef<CConstraint> required(interval->PcnstrRemapForColumn(mp, input));
		if (nullptr == possible.Value() || !required->Contains(possible.Value()))
			return false;
	}
	return 0 < conjuncts->Size();
}

static BOOL
FReferredSubtreeCoversAttrs(CMemoryPool *mp, CExpression *pexpr,
							CExpression *pexprOwner,
							const CColRefArray *pdrgpcrAttrs,
							CExpression *pexprReferring,
							const CColRefArray *pdrgpcrLocal)
{
	if (nullptr == pexpr || nullptr == pexprOwner || nullptr == pdrgpcrAttrs)
	{
		return false;
	}

	if (pexpr == pexprOwner)
	{
		return COperator::EopLogicalGet == pexpr->Pop()->Eopid() &&
			   !CLogicalGet::PopConvert(pexpr->Pop())->HasSecurityQuals();
	}

	for (ULONG ul = 0; ul < pdrgpcrAttrs->Size(); ul++)
	{
		if (!pexpr->DeriveOutputColumns()->FMember((*pdrgpcrAttrs)[ul]))
		{
			return false;
		}
	}

	switch (pexpr->Pop()->Eopid())
	{
		case COperator::EopLogicalSelect:
			return 1 < pexpr->Arity() &&
				   FReferringDomainCoveredByFilter(
					   mp, pexprReferring, pdrgpcrLocal,
					   pdrgpcrAttrs, (*pexpr)[1]) &&
				   FReferredSubtreeCoversAttrs(
					   mp, (*pexpr)[0], pexprOwner, pdrgpcrAttrs,
					   pexprReferring, pdrgpcrLocal);

		case COperator::EopLogicalProject:
			return 0 < pexpr->Arity() &&
				   FReferredSubtreeCoversAttrs(
					   mp, (*pexpr)[0], pexprOwner, pdrgpcrAttrs,
					   pexprReferring, pdrgpcrLocal);

		case COperator::EopLogicalGbAgg:
		{
			CColRefArray *pdrgpcrGroup =
				CLogicalGbAgg::PopConvert(pexpr->Pop())->Pdrgpcr();
			for (ULONG ul = 0; ul < pdrgpcrAttrs->Size(); ul++)
			{
				BOOL fGrouped = false;
				for (ULONG ulGroup = 0;
					 ulGroup < pdrgpcrGroup->Size() && !fGrouped; ulGroup++)
				{
					fGrouped = ((*pdrgpcrAttrs)[ul] == (*pdrgpcrGroup)[ulGroup]);
				}
				if (!fGrouped)
				{
					return false;
				}
			}
			return 0 < pexpr->Arity() &&
				   FReferredSubtreeCoversAttrs(
					   mp, (*pexpr)[0], pexprOwner, pdrgpcrAttrs,
					   pexprReferring, pdrgpcrLocal);
		}

		default:
			return false;
	}
}

BOOL
CDSLConstraintChecker::FCheckReference(const CDSLRule *prule, const CDSLConstraint *pcon,
									   const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (4 != pdrgpsym->Size())
	{
		return false;
	}
	// positional schema: Reference(t0, a0, t1, a1)
	const CDSLSymbol *psymTab0 = (*pdrgpsym)[0];
	const CDSLSymbol *psymAttr0 = (*pdrgpsym)[1];
	const CDSLSymbol *psymTab1 = (*pdrgpsym)[2];
	const CDSLSymbol *psymAttr1 = (*pdrgpsym)[3];
	if (EdslsymTable != psymTab0->Esymkind() ||
		EdslsymAttrs != psymAttr0->Esymkind() ||
		EdslsymTable != psymTab1->Esymkind() ||
		EdslsymAttrs != psymAttr1->Esymkind())
	{
		return false;
	}

	CExpression *pexprGet0 =
		PexprOwningGetForAttrs(psymTab0, psymAttr0, pmodel);
	CExpression *pexprGet1 =
		PexprOwningGetForAttrs(psymTab1, psymAttr1, pmodel);
	if (nullptr == pexprGet0 || nullptr == pexprGet1)
	{
		return false;
	}
	CTableDescriptor *ptabdesc0 = PtabdescBaseAccess(pexprGet0);
	CTableDescriptor *ptabdesc1 = PtabdescBaseAccess(pexprGet1);
	if (nullptr == ptabdesc0 || nullptr == ptabdesc1)
	{
		return false;
	}
	IMDId *pmdidRel0 = ptabdesc0->MDId();
	IMDId *pmdidRel1 = ptabdesc1->MDId();

	CExpression *pexprReferred = pmodel->PexprTable(psymTab1);
	CExpression *pexprReferring = pmodel->PexprTable(psymTab0);
	CColRefArray *pdrgpcrLocal = pmodel->PdrgpcrAttrs(psymAttr0);
	CColRefArray *pdrgpcrReferred = pmodel->PdrgpcrAttrs(psymAttr1);
	// Compare actual columns, not symbols. Aliases and intersections can name
	// the same keys, and sorting each side independently loses the ON pairing.
	const auto &constraints = *prule->Pdrgpcon();
	for (ULONG i = 0; i < constraints.Size(); ++i)
	{
		if (EdslconCorrelationEquality != constraints[i]->Edslcon()) continue;
		const auto *symbol = (*constraints[i]->Pdrgpsym())[0];
		auto *predicate = pmodel->PexprPred(prule->Pexprdefs()->PsymRefRoot(symbol));
		if (!predicate) return false;
		CAutoRef<CColRefSet> keys(GPOS_NEW(m_mp) CColRefSet(m_mp, pdrgpcrLocal));
		keys->Include(pdrgpcrReferred);
		if (!keys->Equals(predicate->DeriveUsedColumns())) continue;

		CAutoRef<CColRefArray> lhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
		CAutoRef<CColRefArray> rhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
		if (!CDSLMatchView::FSplitJoinPredicate(predicate, pexprReferring,
				lhs.Value(), rhs.Value(), nullptr) ||
			!CDSLMatchView::FAlignJoinKeys(pdrgpcrLocal, pdrgpcrReferred,
				lhs.Value(), rhs.Value(), false /*reorder*/))
			return false;
	}

	IntPtrArray *paisLocal = GPOS_NEW(m_mp) IntPtrArray(m_mp);
	IntPtrArray *paisRef = GPOS_NEW(m_mp) IntPtrArray(m_mp);
	if (!FCollectAttnos(m_mp, psymAttr0, pmodel, paisLocal) ||
		!FCollectAttnos(m_mp, psymAttr1, pmodel, paisRef))
	{
		paisLocal->Release();
		paisRef->Release();
		return false;
	}

	CMDAccessor *pmda = COptCtxt::PoctxtFromTLS()->Pmda();
	BOOL fHolds = false;
	// Either domain derivation or the FK lookup may encounter missing metadata.
	GPOS_TRY
	{
		const BOOL fReferredCovers = FReferredSubtreeCoversAttrs(
			m_mp, pexprReferred, pexprGet1, pdrgpcrReferred, pexprReferring, pdrgpcrLocal);
		fHolds = fReferredCovers && pmdidRel0->Equals(pmdidRel1) &&
			FSameAttnoSequence(paisLocal, paisRef);
		if (!fHolds && fReferredCovers)
		{
			const IMDRelation *prel = pmda->RetrieveRel(pmdidRel0);
			const ULONG ulFK = prel->ForeignKeyCount();
			for (ULONG ul = 0; ul < ulFK && !fHolds; ul++)
			{
				const CMDForeignKey *pfk = prel->ForeignKeyAt(ul);
				if (pfk->IsImmediateEquality() && pfk->RefMdid()->Equals(pmdidRel1) &&
					FSameAttnoPairs(pfk->LocalAttnos(), pfk->RefAttnos(),
								   paisLocal, paisRef))
				{
					fHolds = true;
				}
			}
		}
	}
	GPOS_CATCH_EX(ex)
	{
		if (GPOS_MATCH_EX(ex, gpdxl::ExmaMD, gpdxl::ExmiMDCacheEntryNotFound))
		{
			GPOS_RESET_EX;
			fHolds = false;
		}
		else
		{
			paisLocal->Release();
			paisRef->Release();
			GPOS_RETHROW(ex);
		}
	}
	GPOS_CATCH_END;

	paisLocal->Release();
	paisRef->Release();
	return fHolds;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckEquality
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckEquality(const CDSLRule *prule,
								  const CDSLConstraint *pcon,
								  const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size())
	{
		return false;
	}
	const CDSLSymbol *psymFirst = (*pdrgpsym)[0];
	const CDSLSymbol *psymSecond = (*pdrgpsym)[1];
	CRefCount *pvalFirst = pmodel->PvalLookup(psymFirst);
	CRefCount *pvalSecond = pmodel->PvalLookup(psymSecond);
	if (nullptr == pvalFirst || nullptr == pvalSecond)
	{
		// Target symbols are deliberately unbound during source matching.
		return true;
	}

	switch (pcon->Edslcon())
	{
		case EdslconTableEq:
		{
			CExpression *pexprFirst = pmodel->PexprTable(psymFirst);
			CExpression *pexprSecond = pmodel->PexprTable(psymSecond);
			if (CDSLMatchView::FSameCapturedExpression(pexprFirst, pexprSecond))
			{
				return true;
			}
			// For canonical bindings, compare the complete captured trees below.
			// A base-table check alone would incorrectly admit two different
			// filters; the remapped full-tree comparison preserves that guard.
			if (pcon->FLegacyEquality() && prule->FUsesTypedBindings())
				return false;
			BOOL fFirstAmbiguous = false;
			BOOL fSecondAmbiguous = false;
			CExpression *pexprFirstGet =
				PexprSingleBaseGet(pexprFirst, &fFirstAmbiguous);
			CExpression *pexprSecondGet =
				PexprSingleBaseGet(pexprSecond, &fSecondAmbiguous);
			if (nullptr == pexprFirstGet || nullptr == pexprSecondGet ||
				!PtabdescBaseAccess(pexprFirstGet)->MDId()->Equals(
					PtabdescBaseAccess(pexprSecondGet)->MDId()) ||
				!pexprFirst->DeriveOuterReferences()->Equals(pexprSecond->DeriveOuterReferences()))
				return false;

			// Legacy attribute functions permit table aliases, but not dropping
			// operators above the scan. Rename only the local base columns, then
			// compare complete trees. Equal outer references prevent capture.
			CColRefArray *first_columns = PdrgpcrBaseAccess(pexprFirstGet);
			CColRefArray *second_columns = PdrgpcrBaseAccess(pexprSecondGet);
			if (nullptr == first_columns || nullptr == second_columns ||
				first_columns->Size() != second_columns->Size())
				return false;
			std::unordered_map<INT, CColRef *> attributes;
			for (ULONG i = 0; i < first_columns->Size(); ++i)
			{
				CColRef *column = (*first_columns)[i];
				if (CColRef::EcrtTable != column->Ecrt() ||
					!attributes.emplace(CColRefTable::PcrConvert(column)->AttrNum(), column).second)
					return false;
			}
			UlongToColRefMap *mapping = GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
			BOOL valid = true;
			for (ULONG i = 0; valid && i < second_columns->Size(); ++i)
			{
				CColRef *column = (*second_columns)[i];
				if (CColRef::EcrtTable != column->Ecrt()) { valid = false; break; }
				auto found = attributes.find(CColRefTable::PcrConvert(column)->AttrNum());
				valid = attributes.end() != found &&
					column->RetrieveType()->MDId()->Equals(found->second->RetrieveType()->MDId()) &&
					column->TypeModifier() == found->second->TypeModifier();
				if (valid)
				{
					if (column != found->second)
						valid = mapping->Insert(GPOS_NEW(m_mp) ULONG(column->Id()), found->second);
					attributes.erase(found);
				}
			}
			if (valid)
			{
				CExpression *renamed = pexprSecond->PexprCopyWithRemappedColumns(m_mp, mapping, false);
				valid = CDSLMatchView::FSameCapturedExpression(pexprFirst, renamed);
				renamed->Release();
			}
			mapping->Release();
			return valid;
		}
		case EdslconAttrsEq:
			return FColArraysSemanticEqual(
				prule, pmodel, pmodel->PdrgpcrAttrs(psymFirst),
				pmodel->PdrgpcrAttrs(psymSecond));
		case EdslconSchemaEq:
			return FColArraysSemanticEqual(
				prule, pmodel, pmodel->PdrgpcrSchema(psymFirst),
				pmodel->PdrgpcrSchema(psymSecond));
		case EdslconPredicateEq:
			return CDSLMatchView::FSameCapturedExpression(pmodel->PexprPred(psymFirst),
				pmodel->PexprPred(psymSecond));
		case EdslconFuncEq:
		{
			CExpressionArray *pdrgpexprFirst =
				pmodel->PdrgpexprFunc(psymFirst);
			CExpressionArray *pdrgpexprSecond =
				pmodel->PdrgpexprFunc(psymSecond);
			if (pdrgpexprFirst->Size() != pdrgpexprSecond->Size())
			{
				return false;
			}
			for (ULONG ul = 0; ul < pdrgpexprFirst->Size(); ul++)
			{
				if (!CDSLMatchView::FSameCapturedExpression((*pdrgpexprFirst)[ul], (*pdrgpexprSecond)[ul]))
				{
					return false;
				}
			}
			return true;
		}
		case EdslconScalarEq:
			return CDSLMatchView::FSameCapturedExpression(pmodel->PexprScalar(psymFirst),
				pmodel->PexprScalar(psymSecond));
		case EdslconExprListEq:
			return CDSLMatchView::FSameCapturedExpression(pmodel->PexprExpr(psymFirst),
				pmodel->PexprExpr(psymSecond));
		case EdslconOrderEq:
			return COrderSpec::Equals(pmodel->PdrgposOrder(psymFirst),
									 pmodel->PdrgposOrder(psymSecond));
		case EdslconWindowEq:
			return CDSLMatchView::FSameCapturedExpression(pmodel->PexprWindow(psymFirst),
				pmodel->PexprWindow(psymSecond));
		case EdslconFrameEq:
			return CDSLMatchView::FSameWindowFrames(pmodel->PdrgpwfFrame(psymFirst),
									   pmodel->PdrgpwfFrame(psymSecond));
		case EdslconRankEq:
			return CColRef::Equals(pmodel->PdrgpcrRank(psymFirst),
								 pmodel->PdrgpcrRank(psymSecond));
		default:
			return false;
	}
}
