// Safety of captured scalars, literals and aggregate results on empty input.
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/dsl/ir/CDSLOpTraversal.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "naucrates/md/CMDIdGPDB.h"
#include "naucrates/dxl/gpdb_types.h"
#include "naucrates/md/CMDTypeInt2GPDB.h"
#include "naucrates/md/CMDTypeInt4GPDB.h"
#include "naucrates/md/CMDTypeInt8GPDB.h"
#include "naucrates/base/IDatumInt2.h"
#include "naucrates/base/IDatumInt4.h"
#include "naucrates/base/IDatumInt8.h"
#include "../ir/CDSLAggSymbols.h"

using namespace gpopt;
using namespace gpnaucrates;

namespace
{
BOOL
FUsesRank(const CDSLOp *op, const CDSLRule *rule, const CDSLSymbol *rank)
{
	return dslir::FAnyOp(op, [&](const CDSLOp &node) {
		return EdslopRowNumber == node.Edslop() &&
			rule->PsymBindingOrigin((*node.Pdrgpsym())[2]) == rank;
	});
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
			if (!rule->FUsesTypedBindings()) continue;
			// Derived operands may depend on a sibling not matched yet. Check only
			// ready guards, without keeping speculative materialization bindings.
			CDSLModel *ready = GPOS_NEW(m_mp) CDSLModel(m_mp);
			const BOOL available = model->FCopyExpressionBindingsTo(ready) &&
				materializer.FResolveConstraintInputs(rule, constraint, ready);
			const BOOL valid = !available ||
				(EdslconCorrelationEquality == constraint->Edslcon()
					? FCheckCorrelationEquality(constraint, ready)
				: EdslconDepsDisjoint == constraint->Edslcon()
					? FCheckDepsDisjoint(constraint, ready)
					: FCheckAttrsSize(constraint, ready));
			ready->Release();
			if (!valid) return false;
			continue;
		}
		if (EdslconErrorFree != constraint->Edslcon() &&
			EdslconDeterministic != constraint->Edslcon()) continue;
		const auto *symbol = rule->PsymBindingOrigin((*constraint->Pdrgpsym())[0]);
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
	const CDSLSymbol *psymBound = prule->PsymBindingOrigin(psym);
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
		// A direct comparison needs no temporary scalar, but reading either
		// column can still evaluate a deferred SubPlan.
		const auto *def = !deterministic && prule->FUsesTypedBindings() &&
			EdslsymPred == psymBound->Esymkind() ? prule->Pexprdefs()->Pdef(psymBound) : nullptr;
		if (def && def->Binding() == CDSLExpressionDefinitions::EBuild &&
			def->Edslexpr() == EdslexprNullSafeEq && def->Arity() == 2)
		{
			const auto columns = [&](ULONG i) {
				const auto *sym = prule->PsymBindingOrigin(def->PsymOperand(i));
				return sym && sym->Esymkind() == EdslsymAttrs
					? dynamic_cast<CColRefArray *>(pmodel->PvalLookup(sym)) : nullptr;
			};
			auto *left = columns(0);
			auto *right = columns(1);
			if (dslproperties::FDirectEqualityErrorFree(left, right))
			{
				CAutoRef<CColRefSet> used(GPOS_NEW(m_mp) CColRefSet(m_mp, left));
				used->Include(right);
				return columnsSafe(used.Value());
			}
		}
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
				(COperator::EopLogicalLimit == table->Pop()->Eopid() ||
				 COperator::EopLogicalProject == table->Pop()->Eopid() ||
				 COperator::EopLogicalSelect == table->Pop()->Eopid()))
			{
				// KeyAttrs and the input vector of AttrsIntersect can expose a
				// physical row identity that OutputAttrs deliberately omits.
				for (ULONG i = 0; i < prule->Pdrgpcon()->Size(); ++i)
				{
					const auto *guard = (*prule->Pdrgpcon())[i];
					if ((EdslconKeyAttrs == guard->Edslcon() ||
						 EdslconAttrsIntersect == guard->Edslcon()) &&
						prule->PsymBindingOrigin((*guard->Pdrgpsym())[1]) == psymBound)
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
			if (!deterministic &&
				!dslproperties::FWindowSpecProvablyErrorFree(pmodel->PexprWindowCarrier(psymBound)))
				return false;
			pexpr = pmodel->PexprWindow(psymBound);
			break;
		case EdslsymRank:
		{
			CColRefArray *pdrgpcr = pmodel->PdrgpcrRank(psymBound);
			if (nullptr == pdrgpcr || 1 != pdrgpcr->Size()) return false;
			// Every use of this rank checks its own child during match or construction.
			return FUsesRank(prule->PfragSrc()->PopRoot(), prule, psymBound) ||
				FUsesRank(prule->PfragTgt()->PopRoot(), prule, psymBound);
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
