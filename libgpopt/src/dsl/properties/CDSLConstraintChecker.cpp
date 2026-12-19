//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLConstraintChecker.cpp
//
//	@doc:
//		Implementation of the constraint checker (see CDSLConstraintChecker.h).
//---------------------------------------------------------------------------
#include "gpopt/dsl/ir/CDSLOpTraversal.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"

#include <unordered_set>

#include "gpopt/dsl/CDSLInstantiator.h"
#include "../ir/CDSLAggSymbols.h"
#include "../scalar/CDSLBoolean.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"

#include "gpos/base.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CColRefTable.h"
#include "gpopt/base/CCastUtils.h"
#include "gpopt/base/CPropConstraint.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/mdcache/CMDAccessor.h"
#include "gpopt/metadata/CTableDescriptor.h"
#include "gpopt/operators/CExpression.h"
#include "gpopt/operators/CLogical.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGet.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarCast.h"
#include "gpopt/operators/CScalarCoalesce.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "naucrates/md/CMDIdGPDB.h"
#include "naucrates/md/CMDTypeInt2GPDB.h"
#include "naucrates/md/CMDTypeInt4GPDB.h"
#include "naucrates/md/CMDTypeInt8GPDB.h"
#include "naucrates/dxl/gpdb_types.h"
#include "naucrates/md/IMDRelation.h"
#include "naucrates/base/IDatumInt2.h"
#include "naucrates/base/IDatumInt4.h"
#include "naucrates/base/IDatumInt8.h"

using namespace gpopt;
using namespace gpnaucrates;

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

BOOL
FUsesRank(const CDSLOp *op, const CDSLRule *rule, const CDSLSymbol *rank,
		  CDSLInstantiator &aliases)
{
	return dslir::FAnyOp(op, [&](const CDSLOp &node) {
		return EdslopRowNumber == node.Edslop() &&
			aliases.PsymBindingOrigin(rule, (*node.Pdrgpsym())[2]) == rank;
	});
}

// A single local PostgreSQL heap has a 32-bit block number and a 16-bit
// offset within each block. A successful scan cannot reach the int8 limit.
BOOL
FRankPositionsFit(CExpression *input)
{
	switch (input->Pop()->Eopid())
	{
		case COperator::EopLogicalConstTableGet:
		case COperator::EopLogicalMaxOneRow:
			return true;
		case COperator::EopLogicalGbAgg:
		{
			const auto *agg = CLogicalGbAgg::PopConvert(input->Pop());
			// Empty keys produce at most one row. Each nonempty key group
			// consumes at least one input row and produces at most one row.
			return agg->FGlobal() && !agg->FGeneratesDuplicates() &&
				input->Arity() == 2 && !(*input)[1]->DeriveHasNonScalarFunction() &&
				(agg->Pdrgpcr()->Size() == 0 || FRankPositionsFit((*input)[0]));
		}
		case COperator::EopLogicalGet:
		{
			const auto *table = CLogicalGet::PopConvert(input->Pop())->Ptabdesc();
			return !table->IsPartitioned() &&
				table->GetRelDistribution() == IMDRelation::EreldistrMasterOnly &&
				table->RetrieveRelStorageType() == IMDRelation::ErelstorageHeap;
		}
		case COperator::EopLogicalInnerJoin:
			return dslproperties::FInt4KeyBoundsRows(input) &&
				dslproperties::FQueryDemandInsensitive(input);
		case COperator::EopLogicalLimit:
		{
			const auto *limit = CLogicalLimit::PopConvert(input->Pop());
			if (3 != input->Arity()) return false;
			return (limit->FGlobal() && limit->FHasCount() &&
					dslproperties::FNonnegativeLimitBound((*input)[2])) ||
				FRankPositionsFit((*input)[0]);
		}
		case COperator::EopLogicalSelect:
		case COperator::EopLogicalProject:
		case COperator::EopLogicalSequenceProject:
			return 2 == input->Arity() && !(*input)[1]->DeriveHasNonScalarFunction() &&
				FRankPositionsFit((*input)[0]);
		default:
			return false;
	}
}

BOOL
FAggFuncProvablyNullOnEmpty(CScalarAggFunc *popAgg)
{
	if (popAgg->FCountStar() || popAgg->FCountAny() ||
		IMDId::EmdidGeneral != popAgg->MDId()->MdidType())
	{
		return false;
	}
	const OID oid = CMDIdGPDB::CastMdid(popAgg->MDId())->Oid();
	return GPDB_INT2_AGG_MIN == oid || GPDB_INT2_AGG_MAX == oid ||
		GPDB_INT4_AGG_MIN == oid || GPDB_INT4_AGG_MAX == oid ||
		GPDB_INT8_AGG_MIN == oid || GPDB_INT8_AGG_MAX == oid;
}

BOOL
FScalarInt8Zero(CExpression *pexpr)
{
	if (COperator::EopScalarConst != pexpr->Pop()->Eopid())
	{
		return false;
	}
	IDatum *pdatum = CScalarConst::PopConvert(pexpr->Pop())->GetDatum();
	return !pdatum->IsNull() && IMDType::EtiInt8 == pdatum->GetDatumType() &&
		0 == dynamic_cast<IDatumInt8 *>(pdatum)->Value();
}

BOOL
FAllUsesCoalescedToZero(CExpression *pexpr, CColRef *pcr, BOOL *pfFound)
{
	if (COperator::EopScalarIdent == pexpr->Pop()->Eopid())
	{
		return CScalarIdent::PopConvert(pexpr->Pop())->Pcr() != pcr;
	}
	if (COperator::EopScalarCoalesce == pexpr->Pop()->Eopid() &&
		2 == pexpr->Arity() &&
		COperator::EopScalarIdent == (*pexpr)[0]->Pop()->Eopid() &&
		CScalarIdent::PopConvert((*pexpr)[0]->Pop())->Pcr() == pcr &&
		FScalarInt8Zero((*pexpr)[1]))
	{
		*pfFound = true;
		return true;
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		if (!FAllUsesCoalescedToZero((*pexpr)[ul], pcr, pfFound))
		{
			return false;
		}
	}
	return true;
}

CExpression *
PexprProjectListForAttrs(const CDSLOp *pop, const CDSLSymbol *psymAttrs,
						 const CDSLModel *pmodel)
{
	if (EdslopProj == pop->Edslop() && !pop->FDistinct() &&
		nullptr != pop->Pdrgpsym() && 2 == pop->Pdrgpsym()->Size() &&
		(*pop->Pdrgpsym())[0] == psymAttrs)
	{
		return pmodel->PexprProjList((*pop->Pdrgpsym())[1]);
	}
	for (ULONG ul = 0; ul < pop->UlChildren(); ul++)
	{
		CExpression *pexpr =
			PexprProjectListForAttrs((*pop)[ul], psymAttrs, pmodel);
		if (nullptr != pexpr)
		{
			return pexpr;
		}
	}
	return nullptr;
}

}  // namespace

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::PcrsFromAttrsSym
//
//	@doc:
//		Materialize the columns bound to an attrs symbol as a CColRefSet. NULL if
//		the symbol is unbound (a constraint over an unbound symbol cannot hold).
//---------------------------------------------------------------------------
CColRefSet *
CDSLConstraintChecker::PcrsFromAttrsSym(const CDSLSymbol *psymAttrs,
										const CDSLModel *pmodel) const
{
	CColRefArray *pdrgpcr = pmodel->PdrgpcrAttrs(psymAttrs);
	if (nullptr == pdrgpcr)
	{
		return nullptr;
	}
	CColRefSet *pcrs = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrs->Include(pdrgpcr);
	return pcrs;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckAttrsSub
//
//	@doc:
//		AttrsSub(a,x): x is an attrs, table/subtree, or schema symbol.
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckAttrsSub(const CDSLConstraint *pcon,
									  const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size())
	{
		return false;
	}

	const CDSLSymbol *psymAttrs = (*pdrgpsym)[0];
	const CDSLSymbol *psymSource = (*pdrgpsym)[1];
	if (EdslsymAttrs != psymAttrs->Esymkind() ||
		(EdslsymAttrs != psymSource->Esymkind() &&
		 EdslsymTable != psymSource->Esymkind() &&
		 EdslsymSchema != psymSource->Esymkind()))
	{
		return false;
	}

	// Matching binds only source-fragment symbols. An AttrsSub that describes a
	// target operator's attrs is a construction-time well-formedness condition,
	// not a source applicability premise. Defer it just as WeTune's Model does;
	// operator builders subsequently require the instantiated predicate/attrs to
	// be produced by the rebuilt child. Missing source symbols remain a hard
	// matcher error.
	if (nullptr == pmodel->PvalLookup(psymAttrs))
	{
		return EdslsideTarget == psymAttrs->Eside();
	}
	if (nullptr == pmodel->PvalLookup(psymSource))
	{
		return EdslsideTarget == psymSource->Eside();
	}

	CColRefSet *pcrsAttrs = PcrsFromAttrsSym(psymAttrs, pmodel);
	if (nullptr == pcrsAttrs)
	{
		return false;
	}

	BOOL fHolds = false;
	if (EdslsymAttrs == psymSource->Esymkind())
	{
		CColRefSet *pcrsSource = PcrsFromAttrsSym(psymSource, pmodel);
		if (nullptr != pcrsSource)
		{
			fHolds = pcrsSource->ContainsAll(pcrsAttrs);
			pcrsSource->Release();
		}
	}
	else if (EdslsymTable == psymSource->Esymkind())
	{
		CExpression *pexprTable = pmodel->PexprTable(psymSource);
		fHolds = nullptr != pexprTable &&
				 pexprTable->DeriveOutputColumns()->ContainsAll(pcrsAttrs);
	}
	else
	{
		CColRefArray *pdrgpcrSchema = pmodel->PdrgpcrSchema(psymSource);
		if (nullptr != pdrgpcrSchema)
		{
			CColRefSet *pcrsSchema = GPOS_NEW(m_mp) CColRefSet(m_mp);
			pcrsSchema->Include(pdrgpcrSchema);
			fHolds = pcrsSchema->ContainsAll(pcrsAttrs);
			pcrsSchema->Release();
		}
	}
	pcrsAttrs->Release();
	return fHolds;
}

BOOL
CDSLConstraintChecker::FCheckAttrsEmpty(const CDSLConstraint *pcon,
										 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (1 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}
	const CDSLSymbol *psymAttrs = (*pdrgpsym)[0];
	CColRefArray *pdrgpcr = pmodel->PdrgpcrAttrs(psymAttrs);
	if (nullptr == pdrgpcr)
	{
		return EdslsideTarget == psymAttrs->Eside();
	}
	return 0 == pdrgpcr->Size();
}

BOOL
CDSLConstraintChecker::FCheckAttrsNonEmpty(const CDSLConstraint *pcon,
											const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (1 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}
	CColRefArray *pdrgpcr = pmodel->PdrgpcrAttrs((*pdrgpsym)[0]);
	return nullptr != pdrgpcr && 0 < pdrgpcr->Size();
}

BOOL
CDSLConstraintChecker::FEmptyOrder(const COrderSpecArray *orders)
{
	if (nullptr == orders) return false;
	for (ULONG i = 0; i < orders->Size(); i++)
		if (!(*orders)[i]->IsEmpty()) return false;
	return true;
}

BOOL
CDSLConstraintChecker::FCheckOrderEmpty(const CDSLConstraint *pcon,
										 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (1 != pdrgpsym->Size() ||
		EdslsymOrder != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}
	COrderSpecArray *pdrgpos = pmodel->PdrgposOrder((*pdrgpsym)[0]);
	return nullptr == pdrgpos
		? EdslsideTarget == (*pdrgpsym)[0]->Eside()
		: FEmptyOrder(pdrgpos);
}

BOOL
CDSLConstraintChecker::FRankInputAllowed(const CDSLRule *rule, const CDSLSymbol *rank,
										 CExpression *input) const
{
	if (nullptr == rule) return true;
	for (ULONG i = 0; i < rule->Pdrgpcon()->Size(); ++i)
	{
		const auto *guard = (*rule->Pdrgpcon())[i];
		if (EdslconErrorFree != guard->Edslcon()) continue;
		const auto *operand = (*guard->Pdrgpsym())[0];
		if (EdslsymRank != operand->Esymkind()) continue;
		if (operand == rank) return FRankPositionsFit(input);
		CDSLInstantiator aliases(m_mp);
		if (aliases.PsymBindingOrigin(rule, operand) == aliases.PsymBindingOrigin(rule, rank))
			return FRankPositionsFit(input);
	}
	return true;
}

BOOL
CDSLConstraintChecker::FCheckRankAttrs(const CDSLConstraint *pcon,
										const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymRank != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CColRefArray *pdrgpcrAttrs = pmodel->PdrgpcrAttrs((*pdrgpsym)[0]);
	CColRefArray *pdrgpcrRank = pmodel->PdrgpcrRank((*pdrgpsym)[1]);
	if (nullptr == pdrgpcrAttrs || nullptr == pdrgpcrRank)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside() ||
			EdslsideTarget == (*pdrgpsym)[1]->Eside();
	}
	return 1 == pdrgpcrRank->Size() &&
		CColRef::Equals(pdrgpcrAttrs, pdrgpcrRank);
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckOutputAttrs
//
//	@doc:
//		OutputAttrs(a,t): a is exactly t's logical output set. ORCA Get also
//		derives implicit system columns (ctid/xmin/etc.). Retain them only
//		when explicitly used; every ordinary output remains observable.
//		The attrs symbol is normally target-only, so matching leaves materialization
//		to CDSLInstantiator. Key requirements use the independent Unique constraint.
//		For expression lists, OutputAttrs is the exact ordered output vector.
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckOutputAttrs(const CDSLConstraint *pcon,
										 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		(EdslsymTable != (*pdrgpsym)[1]->Esymkind() &&
		 EdslsymExpr != (*pdrgpsym)[1]->Esymkind()))
	{
		return false;
	}

	const CDSLSymbol *psymAttrs = (*pdrgpsym)[0];
	if (EdslsymExpr == (*pdrgpsym)[1]->Esymkind())
	{
		CExpression *list = pmodel->PexprExpr((*pdrgpsym)[1]);
		CColRefArray *outputs = CDSLExprListUtils::PdrgpcrOutput(m_mp, list);
		if (nullptr == outputs) return false;
		CColRefArray *attrs = pmodel->PdrgpcrAttrs(psymAttrs);
		const BOOL valid = nullptr == attrs ? EdslsideTarget == psymAttrs->Eside()
			: CColRef::Equals(attrs, outputs);
		outputs->Release();
		return valid;
	}
	CExpression *pexprTable = pmodel->PexprTable((*pdrgpsym)[1]);
	if (nullptr == pexprTable)
	{
		return false;
	}

	CColRefArray *pdrgpcrAttrs = pmodel->PdrgpcrAttrs(psymAttrs);
	if (nullptr == pdrgpcrAttrs)
	{
		return EdslsideTarget == psymAttrs->Eside();
	}

	CColRefSet *pcrsLogicalOutput = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CColRefSetIter iter(*pexprTable->DeriveOutputColumns());
	while (iter.Advance())
	{
		if (CDSLColumnDomain::FObservable(iter.Pcr()))
		{
			pcrsLogicalOutput->Include(iter.Pcr());
		}
	}
	CColRefSet *pcrsAttrs = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsAttrs->Include(pdrgpcrAttrs);
	const BOOL fEqual = pcrsLogicalOutput->Equals(pcrsAttrs);
	pcrsLogicalOutput->Release();
	pcrsAttrs->Release();
	return fEqual;
}

BOOL
CDSLConstraintChecker::FCheckSchemaFromAttrs(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymSchema != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CColRefArray *pdrgpcrAttrs =
		pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
	if (nullptr == pdrgpcrAttrs)
	{
		return EdslsideTarget == (*pdrgpsym)[1]->Eside();
	}
	CColRefArray *pdrgpcrSchema =
		pmodel->PdrgpcrSchema((*pdrgpsym)[0]);
	if (nullptr == pdrgpcrSchema)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	return CColRef::Equals(pdrgpcrSchema, pdrgpcrAttrs);
}

BOOL
CDSLConstraintChecker::FCheckFuncAttrs(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (2 != pdrgpsym->Size() ||
		EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymFunc != (*pdrgpsym)[1]->Esymkind())
	{
		return false;
	}
	CExpressionArray *pdrgpexprFuncs =
		pmodel->PdrgpexprFunc((*pdrgpsym)[1]);
	if (nullptr == pdrgpexprFuncs)
	{
		return false;
	}
	CColRefArray *pdrgpcrAttrs =
		pmodel->PdrgpcrAttrs((*pdrgpsym)[0]);
	if (nullptr == pdrgpcrAttrs)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	CColRefSet *pcrsExpected = GPOS_NEW(m_mp) CColRefSet(m_mp);
	for (ULONG ul = 0; ul < pdrgpexprFuncs->Size(); ul++)
	{
		pcrsExpected->Include((*pdrgpexprFuncs)[ul]->DeriveUsedColumns());
	}
	CColRefSet *pcrsActual = GPOS_NEW(m_mp) CColRefSet(m_mp);
	pcrsActual->Include(pdrgpcrAttrs);
	const BOOL fMatches = pcrsExpected->Equals(pcrsActual);
	pcrsExpected->Release();
	pcrsActual->Release();
	return fMatches;
}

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

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckAttrsIntersect
//
//	@doc:
//		Validate the generic ordered column-vector intersection relation. The
//		output is commonly target-side and therefore unbound while matching; in
//		that case the instantiator materializes the same relation lazily.
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckAttrsIntersect(const CDSLConstraint *pcon,
										 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size())
	{
		return false;
	}
	const CDSLSymbol *psymOut = (*pdrgpsym)[0];
	const CDSLSymbol *psymInput = (*pdrgpsym)[1];
	const CDSLSymbol *psymDomain = (*pdrgpsym)[2];
	if ((EdslsymAttrs != psymOut->Esymkind() &&
		 EdslsymSchema != psymOut->Esymkind()) ||
		(psymOut->Esymkind() != psymInput->Esymkind() &&
		 EdslsymTable != psymInput->Esymkind()))
	{
		return false;
	}

	CExpression *relation = EdslsymTable == psymInput->Esymkind()
		? pmodel->PexprTable(psymInput) : nullptr;
	CAutoRef<CColRefArray> relationColumns(nullptr == relation
		? nullptr : relation->DeriveOutputColumns()->Pdrgpcr(m_mp));
	CColRefArray *pdrgpcrInput = nullptr == relation
		? dynamic_cast<CColRefArray *>(pmodel->PvalLookup(psymInput))
		: relationColumns.Value();
	if (nullptr == pdrgpcrInput)
	{
		return false;
	}

	CColRefSet *pcrsDomain = GPOS_NEW(m_mp) CColRefSet(m_mp);
	if (EdslsymTable == psymDomain->Esymkind())
	{
		CExpression *pexprDomain = pmodel->PexprTable(psymDomain);
		if (nullptr == pexprDomain)
		{
			pcrsDomain->Release();
			return false;
		}
		pcrsDomain->Include(pexprDomain->DeriveOutputColumns());
	}
	else if (EdslsymAttrs == psymDomain->Esymkind() ||
			 EdslsymSchema == psymDomain->Esymkind())
	{
		CColRefArray *pdrgpcrDomain =
			dynamic_cast<CColRefArray *>(pmodel->PvalLookup(psymDomain));
		if (nullptr == pdrgpcrDomain)
		{
			pcrsDomain->Release();
			return false;
		}
		pcrsDomain->Include(pdrgpcrDomain);
	}
	else
	{
		pcrsDomain->Release();
		return false;
	}

	CRefCount *pvalOut = pmodel->PvalLookup(psymOut);
	if (nullptr == pvalOut)
	{
		pcrsDomain->Release();
		return EdslsideTarget == psymOut->Eside();
	}
	CColRefArray *pdrgpcrOut = dynamic_cast<CColRefArray *>(pvalOut);
	ULONG ulExpected = 0;
	BOOL fEqual = nullptr != pdrgpcrOut;
	for (ULONG ul = 0; fEqual && ul < pdrgpcrInput->Size(); ul++)
	{
		CColRef *pcr = (*pdrgpcrInput)[ul];
		if (!pcrsDomain->FMember(pcr))
		{
			continue;
		}
		fEqual = ulExpected < pdrgpcrOut->Size() &&
			(*pdrgpcrOut)[ulExpected] == pcr;
		++ulExpected;
	}
	fEqual = fEqual && ulExpected == pdrgpcrOut->Size();
	pcrsDomain->Release();
	return fEqual;
}

BOOL
CDSLConstraintChecker::FCheckAttrsUnion(const CDSLConstraint *pcon,
									 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size())
	{
		return false;
	}
	const BOOL fAttrsUnion = EdslconAttrsUnion == pcon->Edslcon();
	if (!fAttrsUnion && EdslconSchemaUnion != pcon->Edslcon())
	{
		return false;
	}
	if ((fAttrsUnion &&
		 (EdslsymAttrs != (*pdrgpsym)[0]->Esymkind() ||
		  EdslsymAttrs != (*pdrgpsym)[1]->Esymkind() ||
		  EdslsymAttrs != (*pdrgpsym)[2]->Esymkind())) ||
		(!fAttrsUnion &&
		 (EdslsymSchema != (*pdrgpsym)[0]->Esymkind() ||
		  EdslsymSchema != (*pdrgpsym)[1]->Esymkind() ||
		  (EdslsymAttrs != (*pdrgpsym)[2]->Esymkind() &&
		   EdslsymSchema != (*pdrgpsym)[2]->Esymkind()))))
	{
		return false;
	}

	CColRefArray *pdrgpcrLeft =
		dynamic_cast<CColRefArray *>(pmodel->PvalLookup((*pdrgpsym)[1]));
	CColRefArray *pdrgpcrRight =
		dynamic_cast<CColRefArray *>(pmodel->PvalLookup((*pdrgpsym)[2]));
	if (nullptr == pdrgpcrLeft || nullptr == pdrgpcrRight)
	{
		return false;
	}
	CRefCount *pvalOut = pmodel->PvalLookup((*pdrgpsym)[0]);
	if (nullptr == pvalOut)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	CColRefArray *pdrgpcrOut = dynamic_cast<CColRefArray *>(pvalOut);
	if (nullptr == pdrgpcrOut)
	{
		return false;
	}

	CColRefSet *pcrsSeen = GPOS_NEW(m_mp) CColRefSet(m_mp);
	ULONG ulExpected = 0;
	BOOL fEqual = true;
	CColRefArray *rgpdrgpcr[] = {pdrgpcrLeft, pdrgpcrRight};
	for (ULONG ulInput = 0; fEqual && ulInput < 2; ulInput++)
	{
		for (ULONG ul = 0; fEqual && ul < rgpdrgpcr[ulInput]->Size(); ul++)
		{
			CColRef *pcr = (*rgpdrgpcr[ulInput])[ul];
			if (pcrsSeen->FMember(pcr))
			{
				continue;
			}
			pcrsSeen->Include(pcr);
			fEqual = ulExpected < pdrgpcrOut->Size() &&
				(*pdrgpcrOut)[ulExpected] == pcr;
			++ulExpected;
		}
	}
	fEqual = fEqual && ulExpected == pdrgpcrOut->Size();
	pcrsSeen->Release();
	return fEqual;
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
CDSLConstraintChecker::FCheckPredicateAnd(
	const CDSLRule *prule, const CDSLConstraint *pcon,
	const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (nullptr == pdrgpsym || 3 != pdrgpsym->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < 3; ul++)
	{
		if (EdslsymPred != (*pdrgpsym)[ul]->Esymkind())
		{
			return false;
		}
	}
	const CDSLSymbol *output = (*pdrgpsym)[0];
	const BOOL fTargetReachable = FTargetContainsSymbol(
		prule->PfragTgt()->PopRoot(), prule->Pexprdefs(), output);
	if (!fTargetReachable)
	{
		return false;
	}

	CExpression *pexprLeft = pmodel->PexprPred((*pdrgpsym)[1]);
	CExpression *pexprRight = pmodel->PexprPred((*pdrgpsym)[2]);
	if (nullptr == pexprLeft || nullptr == pexprRight)
	{
		return false;
	}

	CExpression *pexprResult = pmodel->PexprPred((*pdrgpsym)[0]);
	if (nullptr == pexprResult)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	pexprLeft->AddRef();
	pexprRight->AddRef();
	CExpression *pexprExpected =
		dslscalar::PexprBooleanConnective(m_mp, pexprLeft, pexprRight, true);
	const BOOL fMatches = CDSLMatchView::FSameCapturedExpression(pexprResult, pexprExpected);
	pexprExpected->Release();
	return fMatches;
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
CDSLConstraintChecker::FCheckWindowFrame(
	const CDSLConstraint *pcon, const CDSLModel *pmodel,
	BOOL fFullPartition) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (1 != pdrgpsym->Size() ||
		EdslsymFrame != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}
	CWindowFrameArray *pdrgpwf = pmodel->PdrgpwfFrame((*pdrgpsym)[0]);
	if (nullptr == pdrgpwf || 0 == pdrgpwf->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < pdrgpwf->Size(); ul++)
	{
		CWindowFrame *pwf = (*pdrgpwf)[ul];
		if (CWindowFrame::IsEmpty(pwf) ||
			CWindowFrame::EfbUnboundedPreceding != pwf->EfbLeading() ||
			(fFullPartition ? CWindowFrame::EfbUnboundedFollowing
							: CWindowFrame::EfbCurrentRow) != pwf->EfbTrailing() ||
			nullptr != pwf->PexprLeading() || nullptr != pwf->PexprTrailing() ||
			(CWindowFrame::EfesNone != pwf->Efes() &&
			 CWindowFrame::EfesNulls != pwf->Efes()))
		{
			return false;
		}
	}
	return true;
}

BOOL
CDSLConstraintChecker::FCheckBoundedRowsFrame(
	const CDSLConstraint *pcon, CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size() ||
		EdslsymFrame != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymScalar != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymScalar != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}
	CWindowFrameArray *pdrgpwf = pmodel->PdrgpwfFrame((*pdrgpsym)[0]);
	CExpression *pexprLeading = nullptr;
	CExpression *pexprTrailing = nullptr;
	for (ULONG ul = 0; nullptr != pdrgpwf && ul < pdrgpwf->Size(); ul++)
	{
		CWindowFrame *pwf = (*pdrgpwf)[ul];
		if (CWindowFrame::IsEmpty(pwf) ||
			CWindowFrame::EfsRows != pwf->Efs() ||
			CWindowFrame::EfbBoundedPreceding != pwf->EfbLeading() ||
			CWindowFrame::EfbBoundedFollowing != pwf->EfbTrailing() ||
			nullptr == pwf->PexprLeading() || nullptr == pwf->PexprTrailing() ||
			(CWindowFrame::EfesNone != pwf->Efes() &&
			 CWindowFrame::EfesNulls != pwf->Efes()) ||
			(nullptr != pexprLeading &&
			 !CDSLMatchView::FSameCapturedExpression(pexprLeading, pwf->PexprLeading())) ||
			(nullptr != pexprTrailing &&
			 !CDSLMatchView::FSameCapturedExpression(pexprTrailing, pwf->PexprTrailing())))
		{
			return false;
		}
		pexprLeading = pwf->PexprLeading();
		pexprTrailing = pwf->PexprTrailing();
	}
	return nullptr != pexprLeading && nullptr != pexprTrailing &&
		   pmodel->FBind((*pdrgpsym)[1], pexprLeading) &&
		   pmodel->FBind((*pdrgpsym)[2], pexprTrailing);
}

BOOL
CDSLConstraintChecker::FCheckRowsFrame(const CDSLConstraint *pcon,
								CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size() ||
		EdslsymFrame != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymFrameBound != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymFrameBound != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}
	CWindowFrameArray *pdrgpwf = pmodel->PdrgpwfFrame((*pdrgpsym)[0]);
	if (nullptr == pdrgpwf || 0 == pdrgpwf->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < pdrgpwf->Size(); ul++)
	{
		CWindowFrame *pwf = (*pdrgpwf)[ul];
		if (CWindowFrame::IsEmpty(pwf) ||
			CWindowFrame::EfsRows != pwf->Efs() ||
			CWindowFrame::EfbDelayedBoundedPreceding == pwf->EfbLeading() ||
			CWindowFrame::EfbDelayedBoundedFollowing == pwf->EfbLeading() ||
			CWindowFrame::EfbDelayedBoundedPreceding == pwf->EfbTrailing() ||
			CWindowFrame::EfbDelayedBoundedFollowing == pwf->EfbTrailing() ||
			(CWindowFrame::EfesNone != pwf->Efes() &&
			 CWindowFrame::EfesNulls != pwf->Efes()))
		{
			return false;
		}
		CDSLFrameBound *leading = GPOS_NEW(m_mp)
			CDSLFrameBound(pwf->EfbLeading(), pwf->PexprLeading());
		CDSLFrameBound *trailing = GPOS_NEW(m_mp)
			CDSLFrameBound(pwf->EfbTrailing(), pwf->PexprTrailing());
		const BOOL matches = pmodel->FBind((*pdrgpsym)[1], leading) &&
			pmodel->FBind((*pdrgpsym)[2], trailing);
		leading->Release();
		trailing->Release();
		if (!matches)
		{
			return false;
		}
	}
	return true;
}

BOOL
CDSLConstraintChecker::FCheckScalarConstant(
	const CDSLConstraint *pcon, const CDSLModel *pmodel, LINT value) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (nullptr == pdrgpsym || 1 != pdrgpsym->Size() ||
		EdslsymScalar != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}

	CExpression *pexpr = pmodel->PexprScalar((*pdrgpsym)[0]);
	if (nullptr == pexpr)
	{
		// A target-only scalar is constructed by CDSLInstantiator.
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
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
			return value == dynamic_cast<IDatumInt2 *>(pdatum)->Value();
		case IMDType::EtiInt4:
			return value == dynamic_cast<IDatumInt4 *>(pdatum)->Value();
		case IMDType::EtiInt8:
			return value == dynamic_cast<IDatumInt8 *>(pdatum)->Value();
		default:
			return false;
	}
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckExprConcat
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckExprConcat(const CDSLConstraint *pcon,
									 const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size() ||
		EdslsymExpr != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymExpr != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymExpr != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}
	CExpression *pexprOut = pmodel->PexprExpr((*pdrgpsym)[0]);
	CExpression *pexprLeft = pmodel->PexprExpr((*pdrgpsym)[1]);
	CExpression *pexprRight = pmodel->PexprExpr((*pdrgpsym)[2]);
	if (nullptr == pexprLeft || nullptr == pexprRight ||
		COperator::EopScalarProjectList != pexprLeft->Pop()->Eopid() ||
		COperator::EopScalarProjectList != pexprRight->Pop()->Eopid())
	{
		return false;
	}

	// A parent SRF cannot be flattened into a child layer that also contains an
	// SRF: doing so changes the row-expansion product. This is the same semantic
	// boundary enforced by ORCA's native project collapse, expressed once in the
	// generic list-composition primitive.
	if (!CDSLExprListUtils::FConcatSafe(pexprLeft, pexprRight))
	{
		return false;
	}
	if (nullptr == pexprOut)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside();
	}
	CExpression *pexprExpected = CDSLExprListUtils::PexprConcat(
		m_mp, pexprLeft, pexprRight);
	const BOOL fMatches = nullptr != pexprExpected &&
		CDSLMatchView::FSameCapturedExpression(pexprOut, pexprExpected);
	CRefCount::SafeRelease(pexprExpected);
	return fMatches;
}

BOOL
CDSLConstraintChecker::FCheckExprNulls(const CDSLConstraint *pcon,
								   const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (3 != pdrgpsym->Size() ||
		EdslsymExpr != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[2]->Esymkind())
	{
		return false;
	}
	CColRefArray *pdrgpcrTemplate = pmodel->PdrgpcrAttrs((*pdrgpsym)[1]);
	CExpression *pexpr = pmodel->PexprExpr((*pdrgpsym)[0]);
	CColRefArray *pdrgpcrOutput = pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
	if (nullptr == pdrgpcrTemplate)
	{
		return false;
	}
	if (nullptr == pexpr && nullptr == pdrgpcrOutput)
	{
		return EdslsideTarget == (*pdrgpsym)[0]->Eside() &&
			EdslsideTarget == (*pdrgpsym)[2]->Eside();
	}
	if (nullptr == pexpr || nullptr == pdrgpcrOutput ||
		COperator::EopScalarProjectList != pexpr->Pop()->Eopid() ||
		pexpr->Arity() != pdrgpcrTemplate->Size() ||
		pexpr->Arity() != pdrgpcrOutput->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		CExpression *pexprElem = (*pexpr)[ul];
		CColRef *pcrTemplate = (*pdrgpcrTemplate)[ul];
		CColRef *pcrOutput = (*pdrgpcrOutput)[ul];
		// Native type-specific NULL datums may have the default typmod;
		// the generated output column must still retain the template's typmod.
		if (COperator::EopScalarProjectElement != pexprElem->Pop()->Eopid() ||
			1 != pexprElem->Arity() ||
			CScalarProjectElement::PopConvert(pexprElem->Pop())->Pcr() != pcrOutput ||
			COperator::EopScalarConst != (*pexprElem)[0]->Pop()->Eopid() ||
			!CScalarConst::PopConvert((*pexprElem)[0]->Pop())->GetDatum()->IsNull() ||
			!pcrOutput->RetrieveType()->MDId()->Equals(
				CScalarConst::PopConvert((*pexprElem)[0]->Pop())->MdidType()) ||
			!pcrTemplate->RetrieveType()->MDId()->Equals(
				pcrOutput->RetrieveType()->MDId()) ||
			pcrTemplate->TypeModifier() != pcrOutput->TypeModifier())
		{
			return false;
		}
	}
	return true;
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

BOOL
CDSLConstraintChecker::FCheckExprSplit(const CDSLConstraint *pcon,
									const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (4 != pdrgpsym->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < 4; ul++)
	{
		if (EdslsymExpr != (*pdrgpsym)[ul]->Esymkind())
		{
			return false;
		}
	}
	CExpression *pexprUpper = pmodel->PexprExpr((*pdrgpsym)[2]);
	CExpression *pexprLower = pmodel->PexprExpr((*pdrgpsym)[3]);
	CExpression *pexprMerged = nullptr;
	CExpression *pexprResidual = nullptr;
	if (!CDSLExprListUtils::FSplit(m_mp, pexprUpper, pexprLower,
									&pexprMerged, &pexprResidual))
	{
		return false;
	}
	CExpression *pexprBoundMerged = pmodel->PexprExpr((*pdrgpsym)[0]);
	CExpression *pexprBoundResidual = pmodel->PexprExpr((*pdrgpsym)[1]);
	const BOOL fMergedValid = nullptr == pexprBoundMerged
		? EdslsideTarget == (*pdrgpsym)[0]->Eside()
		: CDSLMatchView::FSameCapturedExpression(pexprBoundMerged, pexprMerged);
	const BOOL fResidualValid = nullptr == pexprBoundResidual
		? EdslsideTarget == (*pdrgpsym)[1]->Eside()
		: CDSLMatchView::FSameCapturedExpression(pexprBoundResidual, pexprResidual);
	pexprMerged->Release();
	pexprResidual->Release();
	return fMergedValid && fResidualValid;
}

BOOL
CDSLConstraintChecker::FCheckCapturedScalarProperties(const CDSLRule *rule,
	const CDSLModel *model, const CDSLModel *previous) const
{
	CDSLInstantiator materializer(m_mp);
	for (ULONG i = 0; i < rule->Pdrgpcon()->Size(); ++i)
	{
		const auto *constraint = (*rule->Pdrgpcon())[i];
		if (EdslconAttrsSub == constraint->Edslcon())
		{
			const auto *operands = constraint->Pdrgpsym();
			const auto *subset = (*operands)[0];
			const auto *domain = (*operands)[1];
			// A newly bound subset or domain can rule out this list cut or scalar hole.
			if ((nullptr == previous->PvalLookup(subset) || nullptr == previous->PvalLookup(domain)) &&
				nullptr != model->PvalLookup(subset) && nullptr != model->PvalLookup(domain) &&
				!FCheckAttrsSub(constraint, model))
				return false;
			continue;
		}
		if (EdslconCorrelationEquality == constraint->Edslcon() ||
			EdslconDepsDisjoint == constraint->Edslcon() ||
			EdslconAttrsNonEmpty == constraint->Edslcon())
		{
			// Derived operands may depend on a sibling not matched yet. Check only
			// ready guards, without keeping speculative materialization bindings.
			CDSLModel *ready = GPOS_NEW(m_mp) CDSLModel(m_mp);
			const BOOL available = model->FCopyExpressionBindingsTo(ready) &&
				materializer.FMaterializeConstraintBindings(rule, constraint, ready, true);
			const BOOL valid = !available ||
				(EdslconCorrelationEquality == constraint->Edslcon()
					? FCheckCorrelationEquality(constraint, ready)
				: EdslconDepsDisjoint == constraint->Edslcon()
					? FCheckDepsDisjoint(constraint, ready)
					: FCheckAttrsNonEmpty(constraint, ready));
			ready->Release();
			if (!valid) return false;
			continue;
		}
		if (EdslconErrorFree != constraint->Edslcon() &&
			EdslconDeterministic != constraint->Edslcon()) continue;
		const auto *symbol = materializer.PsymBindingOrigin(rule, (*constraint->Pdrgpsym())[0]);
		// Nested constructors also capture scalar/predicate values; their guards
		// must participate before committing the Context candidate.
		if (nullptr != symbol &&
			(EdslsymScalar == symbol->Esymkind() || EdslsymPred == symbol->Esymkind() ||
			 EdslsymExpr == symbol->Esymkind()) &&
			nullptr == previous->PvalLookup(symbol) &&
			nullptr != model->PvalLookup(symbol) &&
			!FCheckScalarProperty(rule, constraint, model, materializer))
			return false;
	}
	return true;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckScalarProperty
//
//	@doc:
//		Port the expression-safety guards used by WeTune's newer proof backends.
//		Project attrs bind only their dependency columns, so recover the exact
//		captured project list before checking it. Error freedom is intentionally
//		conservative until ORCA metadata exposes operator/function error behavior;
//		determinism additionally excludes stable/volatile, set-returning and
//		subquery-bearing trees without a query-level repeatability proof.
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckScalarProperty(const CDSLRule *prule,
										 const CDSLConstraint *pcon,
										 const CDSLModel *pmodel,
										 CDSLInstantiator &materializer) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (1 != pdrgpsym->Size())
	{
		return false;
	}
	const CDSLSymbol *psym = (*pdrgpsym)[0];
	// Inspect the original artifact, even when a derived alias already has a
	// value. In particular, Proj attrs also carry a source scalar-list contract.
	const CDSLSymbol *psymBound = materializer.PsymBindingOrigin(prule, psym);
	if (nullptr == psymBound) return false;
	const BOOL deterministic = EdslconDeterministic == pcon->Edslcon();
	const auto columnsSafe = [&](const CColRefSet *used) {
		return pmodel->FDeferredColumnsProvablySafe(used, deterministic);
	};
	const auto scalarSafe = [&](CExpression *value) {
		return (deterministic ? dslproperties::FScalarTreeProvablyDeterministic(value)
			: dslproperties::FScalarTreeProvablyErrorFree(value)) && columnsSafe(value->DeriveUsedColumns());
	};
	if (nullptr == pmodel->PvalLookup(psymBound))
	{
		// Inspect exactly what target construction would build, including nested
		// definitions and aliases. Do not manufacture missing source captures.
		CExpression *pexpr = materializer.PexprInstantiateBinding(prule, psym, pmodel);
		if (nullptr != pexpr)
		{
			const BOOL safe = scalarSafe(pexpr);
			pexpr->Release();
			return safe;
		}
		// A missing capture is not evidence of scalar safety.
		return false;
	}

	CExpression *pexpr = nullptr;
	switch (psymBound->Esymkind())
	{
		case EdslsymAttrs:
			// ErrorFree on named aggregate outputs checks their actual producer.
			// A function-symbol guard below remains independent of input size.
			if (!deterministic && prule->FUsesTypedBindings() &&
				dslir::FAnyOp(prule->PfragSrc()->PopRoot(), [&](const CDSLOp &node) {
					dslir::SAggSymbols agg;
					if (!dslir::SAggSymbols::FRead(&node, &agg) || agg.outputs != psymBound)
						return false;
					CExpression *group = pmodel->PexprAggBinding(agg.schema);
					return !group || !dslproperties::FAggregateTreeProvablyErrorFree(
						(*group)[1], (*group)[0]);
				}))
				return false;
			pexpr = PexprProjectListForAttrs(
				prule->PfragSrc()->PopRoot(), psymBound, pmodel);
			// Ordinary columns are values; deferred SubPlan outputs still evaluate.
			// Project-defined attrs retain their exact scalar list above.
			if (nullptr == pexpr)
			{
				CColRefArray *attrs = pmodel->PdrgpcrAttrs(psymBound);
				if (nullptr == attrs) return false;
				CAutoRef<CColRefSet> used(GPOS_NEW(m_mp) CColRefSet(m_mp));
				used->Include(attrs);
				return columnsSafe(used.Value());
			}
			break;
		case EdslsymFunc:
		{
			CExpressionArray *pdrgpexpr = pmodel->PdrgpexprFunc(psymBound);
			if (nullptr == pdrgpexpr)
			{
				return false;
			}
			for (ULONG ul = 0; ul < pdrgpexpr->Size(); ul++)
			{
				CExpression *pexprFunc = (*pdrgpexpr)[ul];
				if (!scalarSafe(pexprFunc)) return false;
			}
			return true;
		}
		case EdslsymPred:
			pexpr = pmodel->PexprPred(psymBound);
			break;
		case EdslsymScalar:
			pexpr = pmodel->PexprScalar(psymBound);
			break;
		case EdslsymTable:
		{
			CExpression *table = pmodel->PexprTable(psymBound);
			if (deterministic && prule->FUsesTypedBindings() && table &&
				COperator::EopLogicalLimit == table->Pop()->Eopid())
			{
				// KeyAttrs and the input vector of AttrsIntersect can expose a
				// physical row identity that OutputAttrs deliberately omits.
				for (ULONG i = 0; i < prule->Pdrgpcon()->Size(); ++i)
				{
					const auto *guard = (*prule->Pdrgpcon())[i];
					if ((EdslconKeyAttrs == guard->Edslcon() ||
						 EdslconAttrsIntersect == guard->Edslcon()) &&
						materializer.PsymBindingOrigin(prule, (*guard->Pdrgpsym())[1]) == psymBound)
						return dslproperties::FRelationalTreeProvablyErrorFree(table, true);
				}
				return dslproperties::FQueryDemandInsensitive(table);
			}
			return dslproperties::FRelationalTreeProvablyErrorFree(table, deterministic);
		}
		case EdslsymExpr:
			pexpr = pmodel->PexprExpr(psymBound);
			break;
		case EdslsymWindow:
			pexpr = pmodel->PexprWindow(psymBound);
			break;
		case EdslsymRank:
		{
			CColRefArray *pdrgpcr = pmodel->PdrgpcrRank(psymBound);
			if (nullptr == pdrgpcr || 1 != pdrgpcr->Size()) return false;
			// Every use of this rank checks its own child during match or construction.
			return FUsesRank(prule->PfragSrc()->PopRoot(), prule, psymBound, materializer) ||
				FUsesRank(prule->PfragTgt()->PopRoot(), prule, psymBound, materializer);
		}
		default:
			break;
	}
	if (nullptr == pexpr)
	{
		return false;
	}

	return scalarSafe(pexpr);
}

BOOL
CDSLConstraintChecker::FCheckNullOnEmpty(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (1 != pdrgpsym->Size() ||
		EdslsymFunc != (*pdrgpsym)[0]->Esymkind())
	{
		return false;
	}
	CExpressionArray *pdrgpexpr =
		pmodel->PdrgpexprFunc((*pdrgpsym)[0]);
	if (nullptr == pdrgpexpr || 0 == pdrgpexpr->Size())
	{
		return false;
	}
	for (ULONG ul = 0; ul < pdrgpexpr->Size(); ul++)
	{
		CExpression *pexpr = (*pdrgpexpr)[ul];
		if (COperator::EopScalarAggFunc != pexpr->Pop()->Eopid() ||
			!FAggFuncProvablyNullOnEmpty(
				CScalarAggFunc::PopConvert(pexpr->Pop())))
		{
			return false;
		}
	}
	return true;
}

BOOL
CDSLConstraintChecker::FCheckEmptyInputCompensation(
	const CDSLConstraint *pcon, const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pcon->Pdrgpsym();
	if (4 != pdrgpsym->Size() ||
		EdslsymExpr != (*pdrgpsym)[0]->Esymkind() ||
		EdslsymExpr != (*pdrgpsym)[1]->Esymkind() ||
		EdslsymAttrs != (*pdrgpsym)[2]->Esymkind() ||
		EdslsymFunc != (*pdrgpsym)[3]->Esymkind())
	{
		return false;
	}
	CExpression *pexprUpper = pmodel->PexprExpr((*pdrgpsym)[0]);
	CExpression *pexprLower = pmodel->PexprExpr((*pdrgpsym)[1]);
	CColRefArray *pdrgpcrOutputs =
		pmodel->PdrgpcrAttrs((*pdrgpsym)[2]);
	CExpressionArray *pdrgpexprFuncs =
		pmodel->PdrgpexprFunc((*pdrgpsym)[3]);
	if (nullptr == pexprUpper || nullptr == pexprLower ||
		nullptr == pdrgpcrOutputs || nullptr == pdrgpexprFuncs ||
		COperator::EopScalarProjectList != pexprUpper->Pop()->Eopid() ||
		COperator::EopScalarProjectList != pexprLower->Pop()->Eopid() ||
		0 == pdrgpexprFuncs->Size() ||
		pdrgpcrOutputs->Size() != pdrgpexprFuncs->Size())
	{
		return false;
	}

	BOOL fHasZeroOnEmpty = false;
	for (ULONG ulFunc = 0; ulFunc < pdrgpexprFuncs->Size(); ulFunc++)
	{
		CExpression *pexprFunc = (*pdrgpexprFuncs)[ulFunc];
		if (COperator::EopScalarAggFunc != pexprFunc->Pop()->Eopid())
		{
			return false;
		}
		CScalarAggFunc *popAgg = CScalarAggFunc::PopConvert(pexprFunc->Pop());
		if (!popAgg->FCountStar() && !popAgg->FCountAny())
		{
			if (!FAggFuncProvablyNullOnEmpty(popAgg))
			{
				return false;
			}
			continue;
		}

		fHasZeroOnEmpty = true;
		CColRef *pcrOutput = (*pdrgpcrOutputs)[ulFunc];
		BOOL fMapped = false;
		for (ULONG ulExpr = 0; ulExpr < pexprLower->Arity(); ulExpr++)
		{
			CExpression *pexprElem = (*pexprLower)[ulExpr];
			if (COperator::EopScalarProjectElement !=
					pexprElem->Pop()->Eopid() ||
				1 != pexprElem->Arity())
			{
				return false;
			}
			CExpression *pexprValue = (*pexprElem)[0];
			if (!pexprValue->DeriveUsedColumns()->FMember(pcrOutput))
			{
				continue;
			}
			if (COperator::EopScalarIdent != pexprValue->Pop()->Eopid() ||
				CScalarIdent::PopConvert(pexprValue->Pop())->Pcr() != pcrOutput)
			{
				return false;
			}
			CColRef *pcrIntermediate =
				CScalarProjectElement::PopConvert(pexprElem->Pop())->Pcr();
			BOOL fFound = false;
			if (pcrIntermediate == pcrOutput ||
				!FAllUsesCoalescedToZero(pexprUpper, pcrIntermediate,
									&fFound) ||
				!fFound)
			{
				return false;
			}
			fMapped = true;
		}
		if (!fMapped || pexprUpper->DeriveUsedColumns()->FMember(pcrOutput))
		{
			return false;
		}
	}
	return fHasZeroOnEmpty;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheckOne
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheckOne(const CDSLRule *prule,
							 const CDSLConstraint *pcon,
								 CDSLModel *pmodel,
								 CDSLInstantiator &materializer) const
{
	switch (pcon->Edslcon())
	{
			case EdslconAttrsSub:
				return (!prule->FUsesTypedBindings() ||
					materializer.FMaterializeConstraintBindings(prule, pcon, pmodel, true)) &&
					FCheckAttrsSub(pcon, pmodel);
			case EdslconAttrsEmpty:
				return FCheckAttrsEmpty(pcon, pmodel);
		case EdslconAttrsNonEmpty:
			return (!prule->FUsesTypedBindings() ||
				materializer.FMaterializeConstraintBindings(prule, pcon, pmodel, true)) &&
				FCheckAttrsNonEmpty(pcon, pmodel);
		case EdslconOrderEmpty:
			return FCheckOrderEmpty(pcon, pmodel);
		case EdslconSliceCompose:
			// The shared materializer resolves aliases, checks all six values,
			// and binds constructive outputs before FCheck can succeed.
			return true;
		case EdslconRankAttrs:
			return FCheckRankAttrs(pcon, pmodel);
		case EdslconKeyAttrs:
		{
			const auto *symbols = pcon->Pdrgpsym();
			CAutoRef<CColRefArray> key(CDSLColumnDomain::PdrgpcrKey(
				m_mp, pmodel->PexprTable(prule->Pexprdefs()->PsymRefRoot((*symbols)[1]))));
			const auto *attrs = pmodel->PdrgpcrAttrs((*symbols)[0]);
			return nullptr != key.Value() && (nullptr == attrs
				? EdslsideTarget == (*symbols)[0]->Eside() : CColRef::Equals(attrs, key.Value()));
		}
		case EdslconOutputAttrs:
			return FCheckOutputAttrs(pcon, pmodel);
		case EdslconSchemaFromAttrs:
			return FCheckSchemaFromAttrs(pcon, pmodel);
		case EdslconFuncAttrs:
			return FCheckFuncAttrs(pcon, pmodel);
		case EdslconPredicateDomainSplit:
			return FCheckPredicateDomainSplit(prule, pcon, pmodel);
		case EdslconAttrsIntersect:
			return FCheckAttrsIntersect(pcon, pmodel);
		case EdslconAttrsUnion:
		case EdslconSchemaUnion:
			return FCheckAttrsUnion(pcon, pmodel);
		case EdslconCorrelationEquality:
			return (!prule->FUsesTypedBindings() ||
				materializer.FMaterializeConstraintBindings(prule, pcon, pmodel, true)) &&
				FCheckCorrelationEquality(pcon, pmodel);
		case EdslconMinimalGrouping:
			return FCheckMinimalGrouping(pcon, pmodel);
		case EdslconUnique:
			return (!prule->FUsesTypedBindings() ||
				materializer.FMaterializeConstraintBindings(prule, pcon, pmodel, true)) &&
				FCheckUnique(pcon, pmodel);
		case EdslconNotNull:
			return FCheckNotNull(pcon, pmodel);
		case EdslconPredicateFalse:
			return FCheckPredicateFalse(pcon, pmodel);
		case EdslconPredicateAnd:
			return FCheckPredicateAnd(prule, pcon, pmodel);
		case EdslconPredicateNotTrue:
		case EdslconPredicateNot:
			return FCheckPredicateNegation(pcon, pmodel);
		case EdslconPredicateNullRejecting:
			// Both operands are observations, never constructive outputs. Resolve
			// typed aliases and metadata before checking, independent of clause order.
			return materializer.FMaterializeConstraintBindings(prule, pcon, pmodel, true) &&
				FCheckPredicateNullRejecting(pcon, pmodel);
		case EdslconPredicateNullSafeEq:
			return FCheckPredicateNullSafeEq(pcon, pmodel);
		case EdslconCumulativeFrame:
			return FCheckWindowFrame(pcon, pmodel, false);
		case EdslconFullPartitionFrame:
			return FCheckWindowFrame(pcon, pmodel, true);
		case EdslconBoundedRowsFrame:
			return FCheckBoundedRowsFrame(pcon, pmodel);
		case EdslconRowsFrame:
			return FCheckRowsFrame(pcon, pmodel);
		case EdslconScalarOne:
			return FCheckScalarConstant(pcon, pmodel, 1);
		case EdslconScalarZero:
			return FCheckScalarConstant(pcon, pmodel, 0);
		case EdslconReference:
			return FCheckReference(pcon, pmodel);
		case EdslconNullOnEmpty:
			return FCheckNullOnEmpty(pcon, pmodel);
		case EdslconEmptyInputCompensation:
			return FCheckEmptyInputCompensation(pcon, pmodel);
		case EdslconErrorFree:
		case EdslconDeterministic:
			return FCheckScalarProperty(prule, pcon, pmodel, materializer);
		case EdslconExprConcat:
			return FCheckExprConcat(pcon, pmodel);
		case EdslconExprNulls:
			return FCheckExprNulls(pcon, pmodel);
		case EdslconTableShared:
			return FCheckTableShared(prule, pcon);
		case EdslconDepsDisjoint:
			return (!prule->FUsesTypedBindings() ||
				materializer.FMaterializeConstraintBindings(prule, pcon, pmodel, true)) &&
				FCheckDepsDisjoint(pcon, pmodel);
		case EdslconExprSplit:
			return FCheckExprSplit(pcon, pmodel);

		default:
			return EdslsymSentinel != CDSLConstraintKindTable::EsymkindEquality(pcon->Edslcon()) &&
				FCheckEquality(prule, pcon, pmodel);
	}
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLConstraintChecker::FCheck
//
//	@doc:
//		All constraints must hold. Early-abort on the first failure (WeTune
//		Model.checkConstraints behaviour).
//---------------------------------------------------------------------------
BOOL
CDSLConstraintChecker::FCheck(const CDSLRule *prule,
								  CDSLModel *pmodel,
							  const CDSLConstraint **ppconFailed,
							  ULONG *pulFailed) const
{
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pmodel);
	if (nullptr != ppconFailed)
	{
		*ppconFailed = nullptr;
	}
	if (nullptr != pulFailed)
	{
		*pulFailed = gpos::ulong_max;
	}

	CDSLConstraintArray *pdrgpcon = prule->Pdrgpcon();
	if (nullptr == pdrgpcon)
	{
		return true;  // no constraints => trivially satisfied
	}

	const ULONG ulCon = pdrgpcon->Size();
	CDSLInstantiator materializer(m_mp);
	for (ULONG ul = 0; ul < ulCon; ul++)
	{
		const CDSLConstraint *constraint = (*pdrgpcon)[ul];
		// Resolve metadata inputs and captured aliases before checking;
		// construct fresh outputs afterwards.
		// In particular, OutputAttrs checks the logical source schema before
		// construction narrows an unbound target to ORCA's live columns.
		const BOOL columns =
			CDSLConstraintKindTable::FColumnDerivation(constraint->Edslcon()) ||
			EdslconPredicateAnd == constraint->Edslcon() ||
			(prule->FUsesTypedBindings() &&
			 EdslconPredicateDomainSplit == constraint->Edslcon());
		if ((columns && !materializer.FMaterializeConstraintBindings(prule, constraint, pmodel, true)) ||
			!FCheckOne(prule, constraint, pmodel, materializer) ||
			!materializer.FMaterializeConstraintBindings(prule, constraint, pmodel, false) ||
			// An unbound target alias may resolve to a non-literal source value.
			// Check its materialized value, not just its permission to be constructed.
			(CDSLConstraintKindTable::FScalarLiteral(constraint->Edslcon()) &&
			 !FCheckOne(prule, constraint, pmodel, materializer)))
		{
			if (nullptr != ppconFailed)
			{
				*ppconFailed = (*pdrgpcon)[ul];
			}
			if (nullptr != pulFailed)
			{
				*pulFailed = ul;
			}
			return false;
		}
	}
	return true;
}

// EOF
