// Constraint operands are observations. Publish fresh outputs only after the
// corresponding guard succeeds, with the same resolver as target construction.
#include "gpopt/dsl/CDSLInstantiator.h"

#include <algorithm>

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/operators/CScalarConst.h"
#include "gpopt/xforms/CXformUtils.h"
#include "naucrates/base/IDatumInt8.h"

using namespace gpopt;

BOOL
CDSLInstantiator::FResolveConstraintInputs(const CDSLRule *rule, const CDSLConstraint *constraint,
										   CDSLModel *model)
{
	if (m_prule && m_prule != rule) return false;
	m_prule = rule;

	const auto kind = constraint->Edslcon();
	if (CDSLConstraintKindTable::FColumnDerivation(kind))
		return FBindPorts(constraint, model, EPorts::Columns);
	if (EdslconPredicateNullRejecting == kind)
		return FBindPorts(constraint, model, EPorts::Guard);
	if (!rule->FUsesTypedBindings()) return true;
	switch (kind)
	{
		case EdslconAttrsSub:
		case EdslconUnique:
		case EdslconDepsDisjoint:
		case EdslconAttrsNonEmpty:
		case EdslconCorrelationEquality:
			return FBindPorts(constraint, model, EPorts::Guard);
		case EdslconPredicateDomainSplit:
			return FBindPorts(constraint, model, EPorts::Partition);
		default:
			return true;
	}
}

BOOL
CDSLInstantiator::FPublishConstraintOutputs(const CDSLConstraint *constraint, CDSLModel *model)
{
	if (!m_prule) return false;
	const auto *ports = constraint->Pdrgpsym();
	switch (constraint->Edslcon())
	{
		case EdslconSliceCompose:
			return FBindSlice(ports, model);
		case EdslconRankAttrs:
			return FBindRank(ports, model);
		case EdslconPredicateAnd:
			return true; // The legacy guard binds and validates the same expression.
		case EdslconOrderEmpty:
		{
			const auto *order = (*ports)[0];
			const auto *root = PsymResolve(order);
			if (auto *bound = model->PdrgposOrder(root))
				return CDSLConstraintChecker::FEmptyOrder(bound) &&
					(root == order || model->FBindDerived(order, bound));
			if (root != order) return false;
			CAutoRef<COrderSpecArray> empty(GPOS_NEW(m_mp) COrderSpecArray(m_mp));
			return model->FBindDerived(order, empty.Value());
		}
		default:
			return FBindPorts(constraint, model, EPorts::Outputs);
	}
}

BOOL
CDSLInstantiator::FBindSlice(const CDSLSymbolArray *ports, CDSLModel *model)
{
	if (6 != ports->Size()) return false;
	CAutoRef<CExpression> value[6];
	LINT number[6] = {};
	for (ULONG i = 0; i < 6; ++i)
	{
		const auto *symbol = (*ports)[i];
		if (EdslsymScalar != symbol->Esymkind()) return false;
		value[i] = PexprResolveScalar(symbol, model);
		if (!value[i].Value())
		{
			if (i < 4 || EdslsideTarget != symbol->Eside() || PsymResolve(symbol) != symbol)
				return false;
			continue;
		}

		// LIMIT/OFFSET are int8. NULL represents an unbounded or default slice.
		if (COperator::EopScalarConst != value[i]->Pop()->Eopid()) return false;
		auto *datum = dynamic_cast<gpnaucrates::IDatumInt8 *>(
			CScalarConst::PopConvert(value[i]->Pop())->GetDatum());
		if (!datum || datum->IsNull() || datum->Value() < 0) return false;
		number[i] = datum->Value();
	}

	const auto &[outerCount, outerOffset, innerCount, innerOffset, count, offset] = number;
	if (innerOffset > gpos::lint_max - outerOffset) return false;
	const LINT remaining = innerCount > outerOffset ? innerCount - outerOffset : 0;
	const LINT result[] = {std::min(outerCount, remaining), innerOffset + outerOffset};
	// Check both outputs before publishing either one, including a shared output.
	if ((value[4].Value() && count != result[0]) || (value[5].Value() && offset != result[1]) ||
		((*ports)[4] == (*ports)[5] && result[0] != result[1]))
		return false;

	for (ULONG i = 4; i < 6; ++i)
	{
		const auto *symbol = (*ports)[i];
		if (!value[i].Value())
		{
			if (i == 5 && (*ports)[4] == symbol) continue;
			value[i] = CUtils::PexprScalarConstInt8(m_mp, result[i - 4]);
		}
		if (!model->FBindDerived(symbol, value[i].Value())) return false;
	}
	return true;
}


BOOL
CDSLInstantiator::FBindRank(const CDSLSymbolArray *ports, CDSLModel *model)
{
	if (2 != ports->Size()) return false;
	const auto *attrs = (*ports)[0];
	const auto *rank = (*ports)[1];
	const auto *attrsRoot = PsymResolve(attrs);
	const auto *rankRoot = PsymResolve(rank);
	auto *columns = model->PdrgpcrAttrs(attrsRoot);
	auto *ranking = model->PdrgpcrRank(rankRoot);
	// Only fresh target outputs may allocate a rank. Missing references must fail.
	if ((!columns && (attrs != attrsRoot || EdslsideSource == attrs->Eside())) ||
		(!ranking && (rank != rankRoot || EdslsideSource == rank->Eside()))) return false;
	if (!columns && !ranking)
	{
		CAutoRef<CColRefArray> fresh(GPOS_NEW(m_mp) CColRefArray(m_mp));
		fresh->Append(CXformUtils::PcrCreateRowNumber(m_mp));
		return model->FBindDerived(rank, fresh.Value()) && model->FBindDerived(attrs, fresh.Value());
	}

	auto *value = columns ? columns : ranking;
	if (value->Size() != 1 || (columns && ranking && !CColRef::Equals(columns, ranking)))
		return false;
	const auto publish = [&](const CDSLSymbol *symbol, const CColRefArray *bound) {
		return bound ? CColRef::Equals(bound, value) : model->FBindDerived(symbol, value);
	};
	return publish(attrs, model->PdrgpcrAttrs(attrs)) && publish(rank, model->PdrgpcrRank(rank));
}

BOOL
CDSLInstantiator::FBindPorts(const CDSLConstraint *constraint, CDSLModel *model, EPorts ports)
{
	const auto *symbols = constraint->Pdrgpsym();
	const auto kind = constraint->Edslcon();
	for (ULONG i = 0; i < symbols->Size(); i++)
	{
		const CDSLSymbol *symbol = (*symbols)[i];
		// Resolve aliases before checking. Partition outputs stay unbound as a group.
		EDslSymbolKind role =
			CDSLConstraintKindTable::EsymkindDerivedOutput(kind, i);
		if (EPorts::Partition == ports && EdslsymSentinel != role) continue;
		if (EPorts::Columns == ports &&
			(i == 0 ? PsymResolve(symbol) == symbol : !m_prule->FUsesTypedBindings())) continue;
		if (EdslconAttrsIntersect == kind && 0 == i)
		{
			role = (*symbols)[0]->Esymkind();
		}
		const BOOL target = EdslsideTarget == symbol->Eside();
		if (ports == EPorts::Guard || (ports != EPorts::Outputs && target))
			role = symbol->Esymkind();
		if (EdslsymSentinel == role && target &&
			(EdslsymAttrs == symbol->Esymkind() || EdslsymSchema == symbol->Esymkind()) &&
			PsymResolve(symbol) != symbol)
			role = symbol->Esymkind();
		if (EdslsymSentinel == role) continue;
		if (role != symbol->Esymkind()) return false;
		if (model->PvalLookup(symbol)) continue;

		CAutoRef<CRefCount> owned;
		CRefCount *value = nullptr;
		switch (role)
		{
			case EdslsymTable: value = model->PexprTable(PsymResolve(symbol)); break;
			case EdslsymFunc: owned = PdrgpexprResolveFunctions(symbol, model); break;
			case EdslsymPred: owned = PexprResolvePredicate(symbol, model); break;
			case EdslsymAttrs:
			case EdslsymSchema: value = PdrgpcrResolveCols(symbol, model); break;
			case EdslsymScalar: owned = PexprResolveScalar(symbol, model); break;
			case EdslsymExpr: owned = PexprResolveExpr(symbol, model); break;
			default: return false;
		}
		if (owned.Value()) value = owned.Value();
		if (!value) return false;

		// Publish the root too so later consumers reuse its column identities.
		const CDSLSymbol *root = PsymResolve(symbol);
		if (root != symbol && EdslsideSource != root->Eside() && !model->FBindDerived(root, value))
			return false;
		if (!model->FBindDerived(symbol, value)) return false;
	}
	// Indirect Bind outputs need publishing once. Speculative checks use fresh
	// models, so each must receive the complete set of cached identities.
	const ULONG first = model == m_constraint_model ? m_published_columns : 0;
	const ULONG end = m_derived_columns.Size();
	if (first == end) return true;
	const BOOL valid = m_derived_columns.FAll([model](const CDSLSymbol *key, CColRefArray *columns) {
		return EdslsideTarget != key->Eside() || model->FBindDerived(key, columns);
	}, first);
	if (valid && model == m_constraint_model) m_published_columns = end;
	return valid;
}
