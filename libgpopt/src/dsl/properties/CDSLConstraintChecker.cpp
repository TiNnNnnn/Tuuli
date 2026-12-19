// Schedule input resolution, guard checks and publication of derived bindings.
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLInstantiator.h"

using namespace gpopt;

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
			return FCheckAttrsSize(pcon, pmodel);
		case EdslconAttrsNonEmpty:
			return (!prule->FUsesTypedBindings() ||
				materializer.FMaterializeConstraintBindings(prule, pcon, pmodel, true)) &&
				FCheckAttrsSize(pcon, pmodel);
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
		case EdslconFullPartitionFrame:
		case EdslconBoundedRowsFrame:
		case EdslconRowsFrame:
			return FCheckWindowFrame(pcon, pmodel);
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
