//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLInstantiatorProjection.cpp
// Projection and DISTINCT builders, including captured compatibility views.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/operators/CExpressionUtils.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "CDSLInstantiatorUtils.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRef.h"
#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/CKeyCollection.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalGbAggDeduplicate.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CLogicalSetOp.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{

const CDSLOp *
PopSourceProjForSchema(const CDSLOp *op, const CDSLSymbol *schema)
{
	const auto *symbols = op->Pdrgpsym();
	if (op->Edslop() == EdslopProj && symbols &&
		(symbols->Size() == 2 || symbols->Size() == 3) && (*symbols)[1] == schema)
		return op;
	for (ULONG i = 0; i < op->UlChildren(); ++i)
		if (const auto *found = PopSourceProjForSchema((*op)[i], schema)) return found;
	return nullptr;
}

// A SetOp's explicit input vector and output schema define an ordered SELECT
// program. Merely having two equally sized column vectors does not.
const CDSLOp *
PopSetProjectionSource(const CDSLOp *pop, const CDSLSymbol *attrs,
					   const CDSLSymbol *schema)
{
	if ((EdslopUnion == pop->Edslop() || EdslopIntersect == pop->Edslop() ||
		 EdslopExcept == pop->Edslop()) && nullptr != pop->Pdrgpsym() &&
		4 == pop->Pdrgpsym()->Size() && (*pop->Pdrgpsym())[1] == schema &&
		((*pop->Pdrgpsym())[2] == attrs || (*pop->Pdrgpsym())[3] == attrs))
		return pop;
	for (ULONG i = 0; i < pop->UlChildren(); ++i)
	{
		const CDSLOp *found = PopSetProjectionSource((*pop)[i], attrs, schema);
		if (nullptr != found)
			return found;
	}
	return nullptr;
}

BOOL
FColArraysSameSet(CMemoryPool *mp, const CColRefArray *left, const CColRefArray *right)
{
	if (CColRef::Equals(left, right)) return true;
	CAutoRef<CColRefSet> lhs(GPOS_NEW(mp) CColRefSet(mp, left));
	CAutoRef<CColRefSet> rhs(GPOS_NEW(mp) CColRefSet(mp, right));
	return lhs->Equals(rhs.Value());
}

// An inner join can multiply outer rows. A projected non-null outer key
// still determines every projected outer column, even after multiplication.
CLogicalGbAgg *
PopJoinDedup(CMemoryPool *mp, CExpression *input, CColRefArray *columns)
{
	// A correlated DISTINCT keeps its grouping scope for each outer binding.
	if (COperator::EopLogicalInnerJoin != input->Pop()->Eopid() ||
		input->Arity() != 3 || input->DeriveOuterReferences()->Size())
		return nullptr;
	auto *outer = (*input)[0];
	if (!FColSetContainsArray(outer->DeriveOutputColumns(), columns)) return nullptr;
	CAutoRef<CColRefArray> key(CDSLColumnDomain::PdrgpcrKey(mp, outer));
	if (!key.Value() || !key->Size() ||
		!FColSetContainsArray(outer->DeriveNotNullColumns(), key.Value()))
		return nullptr;
	for (ULONG i = 0; i < key->Size(); ++i)
		if (gpos::ulong_max == columns->IndexOf((*key.Value())[i])) return nullptr;
	columns->AddRef();
	return GPOS_NEW(mp) CLogicalGbAggDeduplicate(mp, columns, COperator::EgbaggtypeGlobal, key.Reset());
}

// A restricted grouping schema can keep the captured semijoin key only when
// it is still a non-null unique key of the input to this DISTINCT.
CLogicalGbAgg *
PopRestrictedDedup(CMemoryPool *mp, const CDSLRule *rule, const CDSLModel *model,
                   const CDSLSymbol *schema, CColRefArray *columns, CExpression *input)
{
	for (ULONG j = 0; j < rule->Pdrgpcon()->Size(); ++j)
	{
		const auto *constraint = (*rule->Pdrgpcon())[j];
		const auto *symbols = constraint->Pdrgpsym();
		if (EdslconAttrsIntersect != constraint->Edslcon() || (*symbols)[0] != schema ||
			EdslsymSchema != (*symbols)[1]->Esymkind())
			continue;
		auto *capture = model->PexprVirtualIdentityProj((*symbols)[1]);
		if (nullptr == capture ||
			COperator::EopLogicalGbAggDeduplicate != capture->Pop()->Eopid())
			continue;
		auto *op = CLogicalGbAggDeduplicate::PopConvert(capture->Pop());
		auto *key = op->PdrgpcrKeys();
		const auto *inputKeys = input->DeriveKeyCollection();
		if (!op->FGlobal() || op->FGeneratesDuplicates() || !key->Size() ||
			nullptr == inputKeys || !FColSetContainsArray(input->DeriveNotNullColumns(), key))
			continue;
		CAutoRef<CColRefSet> keySet(GPOS_NEW(mp) CColRefSet(mp));
		keySet->Include(key);
		if (!inputKeys->FKey(keySet.Value(), false))
			continue;
		for (ULONG i = 0; i < key->Size(); ++i)
			if (gpos::ulong_max == columns->IndexOf((*key)[i])) return nullptr;
		key->AddRef();
		columns->AddRef();
		return GPOS_NEW(mp) CLogicalGbAggDeduplicate(mp, columns, COperator::EgbaggtypeGlobal, key);
	}
	return nullptr;
}

BOOL
FGroupingColumnsMatch(CMemoryPool *mp, CColRefArray *declared, CColRefArray *bound)
{
	if (declared->Size() <= bound->Size())
		return CColRef::Equals(declared, bound);
	CAutoRef<CColRefArray> columns(CDSLColumnDomain::PdrgpcrGroupingColumns(mp, declared));
	return CColRef::Equals(columns.Value(), bound);
}

const CLogicalGbAgg *
PopGlobalDedup(CExpression *expr)
{
	if (!expr || expr->Arity() != 2 ||
		(COperator::EopLogicalGbAgg != expr->Pop()->Eopid() &&
		 COperator::EopLogicalGbAggDeduplicate != expr->Pop()->Eopid()) ||
		COperator::EopScalarProjectList != (*expr)[1]->Pop()->Eopid() || (*expr)[1]->Arity())
		return nullptr;
	const auto *agg = CLogicalGbAgg::PopConvert(expr->Pop());
	return agg->FGlobal() ? agg : nullptr;
}

// Removing pure grouping layers changes multiplicities, but preserves all
// tuples of the surviving keys, including functional dependencies among them.
CExpression *
PexprGroupingInput(CMemoryPool *mp, CExpression *source, CExpression *child, CColRefArray *keys)
{
	const auto *agg = PopGlobalDedup(source);
	if (!agg || !FGroupingColumnsMatch(mp, agg->Pdrgpcr(), keys))
		return nullptr;
	CExpression *input = CDSLMatchView::PexprDedupInput(source);
	const BOOL unsplitOuter = input == (*source)[0];
	// Rebuilding an unchanged input must not invent a minimal grouping key.
	if (input != child && input->Matches(child))
		input = child;
	while (input != child)
	{
		const auto *inner = PopGlobalDedup(input);
		if (!inner) return nullptr;
		const auto *groupKeys = inner->Pdrgpcr();
		for (ULONG i = 0; i < keys->Size(); ++i)
			if (gpos::ulong_max == groupKeys->IndexOf((*keys)[i])) return nullptr;
		CExpression *stage = (*input)[0];
		input = CDSLMatchView::PexprDedupInput(input);
		// Keep the actual input of the removed Global, including its partial stage.
		if (input == child)
		{
			if (unsplitOuter) input = stage;
			break;
		}
	}
	// Removing a group must preserve the owner of each retained column.
	const CColRefSet *oldOutputs = (*source)[0]->DeriveOutputColumns();
	const CColRefSet *newOutputs = input->DeriveOutputColumns();
	for (ULONG i = 0; i < keys->Size(); ++i)
		if (oldOutputs->FMember((*keys)[i]) != newOutputs->FMember((*keys)[i]))
			return nullptr;
	return input;
}

// A project list made exclusively of column references can be deduplicated on
// those referenced columns directly. Besides avoiding a redundant Project, this
// preserves the dependency columns that existing parents may still require.
// Any non-leaf scalar must instead be evaluated before deduplication.
BOOL
FProjectListIsColumnOnly(const CExpression *pexprProjectList)
{
	if (nullptr == pexprProjectList ||
		COperator::EopScalarProjectList != pexprProjectList->Pop()->Eopid())
	{
		return false;
	}
	for (ULONG ul = 0; ul < pexprProjectList->Arity(); ul++)
	{
		CExpression *pexprElem = (*pexprProjectList)[ul];
		if (COperator::EopScalarProjectElement != pexprElem->Pop()->Eopid() ||
			1 != pexprElem->Arity() ||
			COperator::EopScalarIdent != (*pexprElem)[0]->Pop()->Eopid())
		{
			return false;
		}
	}
	return true;
}

// Consume the child while preserving the order, flags, offset and count.
CExpression *
PexprRestoreLimitShell(CMemoryPool *mp, CExpression *shell, CExpression *child)
{
	GPOS_ASSERT(COperator::EopLogicalLimit == shell->Pop()->Eopid() && shell->Arity() == 3);
	if (COperator::EopLogicalLimit == (*shell)[0]->Pop()->Eopid() && (*shell)[0]->Arity() == 3)
		child = PexprRestoreLimitShell(mp, (*shell)[0], child);
	shell->Pop()->AddRef();
	(*shell)[1]->AddRef();
	(*shell)[2]->AddRef();
	return GPOS_NEW(mp) CExpression(mp, shell->Pop(), child, (*shell)[1], (*shell)[2]);
}
}  // namespace

// Both regular and semi-join dedup operators implement DISTINCT. Reusing a
// same-key global dedup is idempotence, not a bound on rule application depth.
BOOL
gpopt::dslinstantiator::FSameGlobalDedup(CMemoryPool *mp, CExpression *expression,
				 CColRefArray *grouping)
{
	const auto *aggregate = PopGlobalDedup(expression);
	return aggregate && FColArraysSameSet(mp, aggregate->Pdrgpcr(), grouping);
}

// Column substitution can turn an alias into x := x. Project is compute-scalar
// in ORCA: x already passes through from the child and must not be redefined.
// Consume both arguments, preserving the original list when no alias changes.
CExpression *
gpopt::dslinstantiator::PexprProjectWithoutSelfAliases(CMemoryPool *mp, CExpression *child,
								 CExpression *list)
{
	// Allocate a replacement vector only after encountering the first self-alias.
	CAutoRef<CExpressionArray> elements;
	for (ULONG i = 0; i < list->Arity(); ++i)
	{
		auto *element = (*list)[i];
		auto *output = CScalarProjectElement::PopConvert(element->Pop())->Pcr();
		auto *value = (*element)[0];
		if (COperator::EopScalarIdent == value->Pop()->Eopid() &&
			output == CScalarIdent::PopConvert(value->Pop())->Pcr())
		{
			if (!child->DeriveOutputColumns()->FMember(output))
			{
				list->Release();
				child->Release();
				return nullptr;
			}
			if (!elements.Value())
			{
				elements = GPOS_NEW(mp) CExpressionArray(mp);
				for (ULONG j = 0; j < i; ++j)
				{
					(*list)[j]->AddRef();
					elements->Append((*list)[j]);
				}
			}
		}
		else if (elements.Value())
		{
			element->AddRef();
			elements->Append(element);
		}
	}
	if (elements.Value())
	{
		list->Release();
		list = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), elements.Reset());
	}
	// An empty Project is an identity carrier, not another computation. Keep
	// one carrier for its interface, without stacking it on an identical one.
	if (0 == list->Arity() && COperator::EopLogicalProject == child->Pop()->Eopid() &&
		2 == child->Arity() && 0 == (*child)[1]->Arity())
	{
		list->Release();
		return child;
	}
	return GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CLogicalProject(mp), child, list);
}

// Borrowed bindings for this projection. The rebuilt relational input is owned
// by the selected builder and transferred to the returned expression.
struct CDSLInstantiator::SProjection
{
	const CDSLOp *target;
	const CDSLOp *source;
	const CDSLSymbol *attrsSymbol;
	const CDSLSymbol *schemaSymbol;
	CColRefArray *attrs;
	CColRefArray *schema;
	CExpression *list;
	CExpression *carrier;
	BOOL joinInput;

	BOOL FCapturedGrouping() const
	{
		return source && source->FDistinct() && target->FDistinct() &&
			source->Pdrgpsym()->Size() == 2 && target->Pdrgpsym()->Size() == 2 &&
			attrs && schema && (carrier || (attrsSymbol == (*source->Pdrgpsym())[0] &&
				CColRef::Equals(attrs, schema)));
	}
};

CExpression *
CDSLInstantiator::PexprBuildProj(const CDSLOp *pop, const CDSLModel *model, BOOL joinInput) const
{
	const auto *symbols = pop->Pdrgpsym();
	const BOOL typed = m_prule->FUsesTypedBindings();
	if (pop->UlChildren() != 1 || !symbols ||
		(symbols->Size() != 2 && !(typed && symbols->Size() == 3)))
		return nullptr;

	CAutoRef<CExpression> child(PexprBuild((*pop)[0], model));
	if (!child.Value()) return nullptr;
	const auto *attrs = PsymResolve((*symbols)[0]);
	const auto *schema = PsymResolve((*symbols)[1]);
	auto *list = model->PexprProjList(schema);
	auto *shell = model->PexprProjAggShell(schema);
	const auto *source = (typed || shell || list)
		? PopSourceProjForSchema(m_prule->PfragSrc()->PopRoot(), schema) : nullptr;
	SProjection p{pop, source, attrs, schema, PdrgpcrResolveCols(attrs, model),
		PdrgpcrResolveCols(schema, model), list, model->PexprVirtualIdentityProj(schema), joinInput};

	// A captured two-slot Proj* keeps the original grouping operator.
	if (typed && !p.FCapturedGrouping())
		return PexprBuildTypedProj(p, model, child.Reset());

	if (p.carrier && !pop->FDistinct())
		return p.attrs && p.schema && CColRef::Equals(p.attrs, p.schema) &&
			FColSetContainsArray(child->DeriveOutputColumns(), p.schema)
			? child.Reset() : nullptr;

	if (shell)
	{
		const auto *inputs = source && source->Pdrgpsym()->Size() == 2
			? PdrgpcrResolveCols((*source->Pdrgpsym())[0], model) : nullptr;
		return PexprRestoreProject(m_mp, shell, child.Value(), inputs, p.attrs);
	}
	if (auto *limit = model->PexprProjLimitShell(schema))
		child = PexprRestoreLimitShell(m_mp, limit, child.Reset());

	if (pop->FDistinct())
		return PexprBuildDistinctProj(p, model, child.Reset());
	if (p.list) return PexprRebindProjection(p, model, child.Reset());

	// LogicalProject adds computed columns. An existing schema needs no operator.
	return p.attrs && p.schema && p.schema->Size() &&
		FColArraysSameSet(m_mp, p.attrs, p.schema) &&
		FColSetContainsArray(child->DeriveOutputColumns(), p.schema)
		? child.Reset() : nullptr;
}

CExpression *
CDSLInstantiator::PexprRebindProjection(const SProjection &p,
	const CDSLModel *model, CExpression *child) const
{
	const auto *inputs = p.source && p.source->Pdrgpsym()->Size() == 2
		? PdrgpcrResolveCols((*p.source->Pdrgpsym())[0], model) : nullptr;
	return PexprRebindProject(m_mp, child, inputs, p.attrs, p.list);
}

// Explicit set ports can rename columns positionally. Other two-slot
// projections without a captured computation must be exact identities.
CExpression *
CDSLInstantiator::PexprBuildTypedProj(const SProjection &p,
	const CDSLModel *model, CExpression *input) const
{
	CAutoRef<CExpression> child(input);
	const BOOL distinct = p.target->FDistinct();
	const auto *symbols = p.target->Pdrgpsym();
	const auto *items = symbols->Size() == 3 ? (*symbols)[2] : nullptr;
	CAutoRef<CExpression> list;
	CColRefArray *attrs = p.attrs;
	CColRefArray *schema = p.schema;
	BOOL identity = false;
	if (items)
	{
		list = PexprResolveExpr(items, model);
		// Resolving constructed items can allocate fresh output identities.
		if (!schema) schema = PdrgpcrResolveCols(p.schemaSymbol, model);
		if (!attrs) attrs = PdrgpcrResolveCols(p.attrsSymbol, model);
	}
	else if (p.list)
	{
		p.list->AddRef();
		list = p.list;
	}
	else if (attrs && schema && attrs->Size() == schema->Size())
	{
		identity = CColRef::Equals(attrs, schema);
		const auto *setPort = p.source ? nullptr : PopSetProjectionSource(
			m_prule->PfragSrc()->PopRoot(), p.attrsSymbol, p.schemaSymbol);
		if (setPort)
		{
			// Preserve the remaining UNION ALL for subsequent matches.
			auto *set = model->PexprNaryUnionSource(input);
			if (!distinct && set && CColRef::Equals(attrs,
					CLogicalSetOp::PopConvert(input->Pop())->PdrgpcrOutput()))
				if (auto *tail = CDSLMatchView::PexprUnionAllTail(m_mp, set, schema)) return tail;
		}
		else if ((p.source && !p.carrier) || !identity)
			return nullptr;

		if (identity)
		{
			// Validate the same scope and unique outputs without building x := x for every column.
			CAutoRef<CColRefSet> columns(GPOS_NEW(m_mp) CColRefSet(m_mp, schema));
			if (!input->DeriveOutputColumns()->ContainsAll(columns.Value())) return nullptr;
			if (columns->Size() != schema->Size())
			{
				// Only a grouping key may repeat a column.
				if (setPort || !distinct) return nullptr;
				if (FSameGlobalDedup(m_mp, input, schema)) return child.Reset();
				schema->AddRef();
				return CUtils::PexprLogicalGbAggGlobal(m_mp, schema, child.Reset(),
					GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp)));
			}
			if (setPort && p.joinInput && !distinct) return child.Reset();
			list = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp));
		}
		else
		{
			CAutoRef<CExpressionArray> aliases(GPOS_NEW(m_mp) CExpressionArray(m_mp));
			for (ULONG i = 0; i < schema->Size(); ++i)
			{
				if (!FSameColumnType((*attrs)[i], (*schema)[i]))
				{
					// UNION ALL preserves the input typmod. Use its original columns
					// only when the Join recovers the entire positional map.
					if (!setPort || EdslopUnion != setPort->Edslop() || setPort->FDistinct() ||
						!p.joinInput || distinct) return nullptr;
					CAutoRef<CColRefArray> mapped(PdrgpcrMapToTarget((*p.target)[0], input, schema, model));
					if (!mapped.Value() || !CColRef::Equals(mapped.Value(), attrs)) return nullptr;
					m_elided_unary.push_back(p.target);
					return child.Reset();
				}
				aliases->Append(CUtils::PexprScalarProjectElement(m_mp, (*schema)[i],
					CUtils::PexprScalarIdent(m_mp, (*attrs)[i])));
			}
			list = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), aliases.Reset());
		}
	}

	if (!identity)
	{
		if (!CDSLExprListUtils::FTypedProjectList(list.Value()) ||
			!CDSLExprListUtils::FRowScalar(list.Value()) ||
			!CDSLExprListUtils::FProjectListColumns(m_mp, list.Value(), attrs, schema))
			return nullptr;
		const auto *outputs = input->DeriveOutputColumns();
		for (ULONG i = 0; i < schema->Size(); ++i)
		{
			auto *value = (*(*list.Value())[i])[0];
			if (outputs->FMember((*schema)[i]) &&
				(COperator::EopScalarIdent != value->Pop()->Eopid() ||
				 CScalarIdent::PopConvert(value->Pop())->Pcr() != (*schema)[i]))
				return nullptr;
		}
		if (items ? !FProjectListScope(PsymResolve(items), model, list.Value(), input, attrs, schema)
				  : !outputs->ContainsAll(list->DeriveUsedColumns()))
			return nullptr;
	}

	// LIMIT 1 implements zero-column DISTINCT only when early termination is safe.
	if (!schema->Size() && (distinct || (identity && !input->Pgexpr())))
	{
		if (distinct && !dslproperties::FQueryDemandInsensitive(input)) return nullptr;
		// The one-row, zero-column relation is the identity of a Cartesian
		// product. A plain projection must retain every occurrence.
		if (COperator::EopLogicalInnerJoin == input->Pop()->Eopid() && input->Arity() == 3 &&
			CUtils::FScalarConstTrue((*input)[2]))
		{
			for (ULONG i = 0; i < 2; ++i)
			{
				auto *op = (*input)[i]->Pop();
				if (COperator::EopLogicalConstTableGet != op->Eopid()) continue;
				auto *table = CLogicalConstTableGet::PopConvert(op);
				if (0 != table->PdrgpcrOutput()->Size() || 1 != table->Pdrgpdrgpdatum()->Size()) continue;
				CExpression *other = (*input)[1 - i];
				if (!distinct && !dslproperties::FCardinalityInputProvablySafe(other, true)) break;
				other->AddRef();
				if (distinct) return CExpressionUtils::PexprDistinctEmptyTuple(m_mp, other);
				// A newly built subtree already provides a fresh Memo root.
				// A bound input still needs the identity carrier to avoid a group merge.
				if (m_origin && p.target == m_prule->PfragTgt()->PopRoot() && !other->Pgexpr())
					return other;
				child.Reset()->Release();
				child = other;
				break;
			}
		}
		if (distinct) return CExpressionUtils::PexprDistinctEmptyTuple(m_mp, child.Reset());
	}
	auto *project = PexprProjectWithoutSelfAliases(m_mp, child.Reset(), list.Reset());
	if (!project || (!distinct && !p.carrier)) return project;
	if (!(*project)[1]->Arity())
	{
		auto *base = (*project)[0];
		base->AddRef();
		project->Release();
		project = base;
	}
	if (!distinct || FSameGlobalDedup(m_mp, project, schema)) return project;
	auto *empty = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp));
	if (auto *dedup = PopRestrictedDedup(m_mp, m_prule, model, p.schemaSymbol, schema, project))
		return GPOS_NEW(m_mp) CExpression(m_mp, dedup, project, empty);
	if (auto *dedup = PopJoinDedup(m_mp, project, schema))
		return GPOS_NEW(m_mp) CExpression(m_mp, dedup, project, empty);
	schema->AddRef();
	return CUtils::PexprLogicalGbAggGlobal(m_mp, schema, project, empty);
}

// A fixed-key DISTINCT on a projected branch cannot infer a smaller key.
static CExpression *
PexprFixedDistinct(CMemoryPool *mp, CExpression *child, CColRefArray *keys)
{
	keys->AddRef();
	keys->AddRef();
	auto *op = GPOS_NEW(mp) CLogicalGbAgg(mp, keys, keys,
		COperator::EgbaggtypeGlobal, false, nullptr);
	auto *empty = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp),
		GPOS_NEW(mp) CExpressionArray(mp));
	return GPOS_NEW(mp) CExpression(mp, op, child, empty);
}

CExpression *
CDSLInstantiator::PexprBuildDistinctProj(const SProjection &p,
	const CDSLModel *model, CExpression *input) const
{
	CAutoRef<CExpression> child(input);
	if (!p.attrs || !p.schema || !p.schema->Size() || p.attrs->Size() != p.schema->Size())
		return nullptr;

	const BOOL captured = m_prule->FUsesTypedBindings() && p.FCapturedGrouping();
	CExpression *groupInput = nullptr;
	if (captured && p.carrier && COperator::EopLogicalGbAgg == p.carrier->Pop()->Eopid() &&
		FGroupingColumnsMatch(m_mp, CLogicalGbAgg::PopConvert(p.carrier->Pop())->Pdrgpcr(), p.attrs) &&
		CColRef::Equals(p.attrs, p.schema) &&
		!FColSetContainsArray((*p.carrier)[0]->DeriveOutputColumns(), p.attrs))
	{
		// Outer keys belong to the captured scope and have no SetOp position.
		groupInput = PexprGroupingInput(m_mp, p.carrier, input, p.attrs);
		if (!groupInput) return nullptr;
	}

	// DISTINCT over computed values groups the outputs, never their dependencies.
	if (p.list && !FProjectListIsColumnOnly(p.list))
	{
		CAutoRef<CExpression> project(PexprRebindProjection(p, model, child.Reset()));
		if (!project.Value() || !FColSetContainsArray(project->DeriveOutputColumns(), p.schema))
			return nullptr;
		return PexprFixedDistinct(m_mp, project.Reset(), p.schema);
	}

	// A SetOp output often uses the first arm's identities. Resolve the input
	// positions before testing the other arms' available columns.
	const auto *outputs = input->DeriveOutputColumns();
	CAutoRef<CColRefArray> mappedAttrs, mappedSchema;
	CColRefArray *attrs = p.attrs;
	CColRefArray *schema = p.schema;
	if (!groupInput && !FColSetContainsArray(outputs, attrs))
	{
		mappedAttrs = PdrgpcrMapToTarget((*p.target)[0], input, attrs, model);
		attrs = mappedAttrs.Value();
	}
	if (!groupInput && !FColSetContainsArray(outputs, schema))
	{
		mappedSchema = PdrgpcrMapToTarget((*p.target)[0], input, schema, model);
		schema = mappedSchema.Value();
	}
	if (!attrs || !schema || attrs->Size() != schema->Size() ||
		(!groupInput && !FColSetContainsArray(outputs, attrs)))
		return nullptr;
	for (ULONG i = 0; i < schema->Size(); ++i)
		if (!FSameColumnType((*attrs)[i], (*schema)[i])) return nullptr;

	const BOOL sameKeys = CColRef::Equals(attrs, schema);
	if (!groupInput && captured && sameKeys)
		groupInput = PexprGroupingInput(m_mp, p.carrier, input, attrs);
	if ((!groupInput || (*p.carrier)[0] == input) && FSameGlobalDedup(m_mp, input, attrs) &&
		FColSetContainsArray(outputs, schema))
		return child.Reset();

	if (groupInput)
	{
		// A removed direct global group leaves Select(TRUE) in the native Memo.
		auto *oldInput = (*p.carrier)[0];
		groupInput->AddRef();
		if (oldInput != groupInput && COperator::EopLogicalGbAgg == oldInput->Pop()->Eopid() &&
			CLogicalGbAgg::PopConvert(oldInput->Pop())->FGlobal())
			groupInput = CUtils::PexprLogicalSelect(m_mp, groupInput,
				CUtils::PexprScalarConstBool(m_mp, true));
		p.carrier->Pop()->AddRef();
		(*p.carrier)[1]->AddRef();
		return PexprApplyMinimalGrouping(p.attrsSymbol, p.schemaSymbol,
			GPOS_NEW(m_mp) CExpression(m_mp, p.carrier->Pop(), groupInput, (*p.carrier)[1]));
	}

	// Only the outer DISTINCT still groups the complete set output.
	if (captured && p.target == m_prule->PfragTgt()->PopRoot() &&
		CUtils::FLogicalSetOp(input->Pop()) && p.attrsSymbol == (*p.source->Pdrgpsym())[0] && sameKeys)
	{
		attrs->AddRef();
		auto *empty = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp),
			GPOS_NEW(m_mp) CExpressionArray(m_mp));
		return CUtils::PexprLogicalGbAggGlobal(m_mp, attrs, child.Reset(), empty);
	}

	auto *group = PexprFixedDistinct(m_mp, child.Reset(), attrs);
	if (sameKeys) return group;
	// Expose any missing source identities after grouping on substituted keys.
	CAutoRef<CColRefSet> keys(GPOS_NEW(m_mp) CColRefSet(m_mp, attrs));
	if (FColSetContainsArray(keys.Value(), schema)) return group;
	auto *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
	for (ULONG i = 0; i < schema->Size(); ++i)
		if (!keys->FMember((*schema)[i]))
			items->Append(CUtils::PexprScalarProjectElement(m_mp, (*schema)[i],
				CUtils::PexprScalarIdent(m_mp, (*attrs)[i])));
	auto *list = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), items);
	return GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CLogicalProject(m_mp), group, list);
}
