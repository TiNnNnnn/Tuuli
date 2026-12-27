// Bind and Apply construction, including native SubPlan metadata.
#include "gpopt/dsl/CDSLInstantiator.h"
#include "CDSLInstantiatorUtils.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/cost/ICostModel.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/operators/CLogicalApply.h"
#include "gpopt/operators/CLogicalInnerApply.h"
#include "gpopt/operators/CLogicalInnerCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiApply.h"
#include "gpopt/operators/CLogicalLeftAntiSemiCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftOuterApply.h"
#include "gpopt/operators/CLogicalLeftOuterCorrelatedApply.h"
#include "gpopt/operators/CLogicalLeftSemiApply.h"
#include "gpopt/operators/CLogicalLeftSemiCorrelatedApply.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CLogicalMaxOneRow.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryQuantified.h"
#include "gpopt/xforms/CXform.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

namespace
{
// The scalar SubPlan may be demanded by its condition. Closed, total Boolean
// expressions with the same exact truth value cannot change that demand.
BOOL
FSameSubplanPredicate(CMemoryPool *mp, CExpression *source, CExpression *target)
{
	if (CDSLMatchView::FSameCapturedExpression(source, target)) return true;
	for (CExpression *expr : {source, target})
		if (expr->DeriveUsedColumns()->Size() || expr->DeriveHasSubquery() ||
			!dslproperties::FQueryDemandInsensitive(expr)) return false;
	const auto value = CScalar::EberEvaluate(mp, source);
	return (value == CScalar::EberTrue || value == CScalar::EberFalse || value == CScalar::EberNull) &&
		value == CScalar::EberEvaluate(mp, target);
}

CExpression *
PexprBindApply(CMemoryPool *mp, COperator *apply, CExpression *input,
			   CExpression *query, CExpression *predicate)
{
	// Apply exposes both inputs, including unselected subquery columns.
	if (!input->DeriveOutputColumns()->IsDisjoint(query->DeriveOutputColumns()))
	{
		if (GPOS_FTRACE(EopttracePrintDSLRule))
			GPOS_TRACE(GPOS_WSZ_LIT("DSL_INSTANTIATE_TRACE operator=Bind status=rejected reason=overlapping_child_outputs"));
		apply->Release();
		input->Release();
		query->Release();
		predicate->Release();
		return nullptr;
	}
	return GPOS_NEW(mp) CExpression(mp, apply, input, query, predicate);
}
}  // namespace

CExpression *
CDSLInstantiator::PexprBuildBind(const CDSLOp *pop, const CDSLModel *model) const
{
	CExpression *input = PexprBuild((*pop)[0], model);
	CExpression *value = PexprResolveScalar((*pop->Pdrgpsym())[0], model);
	CColRefArray *outputs = PdrgpcrResolveCols((*pop->Pdrgpsym())[1], model);
	const auto origin = nullptr == value ? COperator::EopSentinel : value->Pop()->Eopid();
	const BOOL existential = COperator::EopScalarSubqueryExists == origin ||
		COperator::EopScalarSubqueryNotExists == origin;
	const BOOL quantified = COperator::EopScalarSubqueryAny == origin ||
		COperator::EopScalarSubqueryAll == origin;
	if (nullptr == input || nullptr == value || nullptr == outputs ||
		1 != outputs->Size() || (!existential && !quantified && origin != COperator::EopScalarSubquery) ||
		(quantified ? 2 : 1) != value->Arity() ||
		input->DeriveOutputColumns()->FMember((*outputs)[0]) ||
		((existential || quantified) ?
		 (!(*outputs)[0]->RetrieveType()->MDId()->Equals(CScalar::PopConvert(value->Pop())->MdidType()) ||
		  (*value)[0]->DeriveOutputColumns()->FMember((*outputs)[0]) ||
		  value->DeriveUsedColumns()->FMember((*outputs)[0])) :
		 ((*outputs)[0] != CScalarSubquery::PopConvert(value->Pop())->Pcr() ||
		  !(*value)[0]->DeriveOutputColumns()->FMember((*outputs)[0]))))
	{
		CRefCount::SafeRelease(input);
		CRefCount::SafeRelease(value);
		return nullptr;
	}
	// Captured values do not authorize new parameters or shadowing of old ones.
	const CColRefSet *parameters = model->PcrsSourceOuter();
	CColRefSetIter used(*value->DeriveUsedColumns());
	while (used.Advance())
	{
		const BOOL local = input->DeriveOutputColumns()->FMember(used.Pcr());
		const BOOL parameter = nullptr != parameters && parameters->FMember(used.Pcr());
		if ((!local && !parameter) || (local && parameter))
		{
			input->Release();
			value->Release();
			return nullptr;
		}
	}
	if (quantified)
	{
		const CColRef *selected = CScalarSubqueryQuantified::PopConvert(value->Pop())->Pcr();
		CExpression *query = (*value)[0];
		// An independent RHS may be cached in the source and rescanned by the SubPlan.
		if (!CDSLMatchView::FQuantifiedScope(query, selected, (*value)[1]) ||
			(query->DeriveOuterReferences()->IsDisjoint(input->DeriveOutputColumns()) &&
			 !dslproperties::FQueryDemandInsensitive(query)))
		{
			input->Release();
			value->Release();
			return nullptr;
		}
		CExpression *comparison = CDSLMatchView::PexprQuantifiedComparison(m_mp, value);
		query->AddRef();
		auto *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
		items->Append(CUtils::PexprScalarProjectElement(m_mp, (*outputs)[0],
			CUtils::PexprScalarConstBool(m_mp, true)));
		query = CUtils::PexprLogicalProject(m_mp, query,
			GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), items), true);
		auto *inner = GPOS_NEW(m_mp) CColRefArray(m_mp);
		inner->Append((*outputs)[0]);
		inner->Append(const_cast<CColRef *>(selected));
		value->Release();
		// The SubPlan owns comparison demand, NULL and empty-set semantics.
		return PexprBindApply(m_mp,
			GPOS_NEW(m_mp) CLogicalLeftOuterCorrelatedApply(m_mp, inner, origin),
			input, query, comparison);
	}
	if (existential)
	{
		CExpression *query = CDSLExprListUtils::PexprExistentialInput((*value)[0]);
		query->AddRef();
		const BOOL eager = 0 == query->DeriveOuterReferences()->Size() &&
			dslproperties::FQueryDemandInsensitive(query) &&
			dslproperties::FDeferredColumnsProvablySafe(input, input->DeriveOutputColumns(), true);
		CExpression *result = nullptr;
		if (eager)
		{
			// A total uncorrelated value can be a real one-row input column,
			// including when a later quantified SubPlan uses it as a parameter.
			query = GPOS_NEW(m_mp) CExpression(m_mp,
				GPOS_NEW(m_mp) CLogicalLimit(m_mp, GPOS_NEW(m_mp) COrderSpec(m_mp), true, true, false),
				query, CUtils::PexprScalarConstInt8(m_mp, 0), CUtils::PexprScalarConstInt8(m_mp, 1));
			query = CUtils::PexprCountStar(m_mp, query);
			result = CUtils::PexprScalarCmp(m_mp, query->DeriveOutputColumns()->PcrFirst(),
				CUtils::PexprScalarConstInt8(m_mp, 0),
				COperator::EopScalarSubqueryExists == origin ? IMDType::EcmptG : IMDType::EcmptEq);
		}
		else result = CUtils::PexprScalarConstBool(m_mp, true);
		auto *items = GPOS_NEW(m_mp) CExpressionArray(m_mp);
		items->Append(CUtils::PexprScalarProjectElement(m_mp, (*outputs)[0], result));
		// The bound result identity is reused; each eager COUNT has private inputs.
		query = CUtils::PexprLogicalProject(m_mp, query,
			GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CScalarProjectList(m_mp), items), false);
		value->Release();
		outputs->AddRef();
		// EXISTS/NOT EXISTS SubPlans preserve demand and false/true on empty input.
		return PexprBindApply(m_mp,
			eager ? static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalLeftOuterApply(
				m_mp, outputs, COperator::EopScalarSubquery)) :
				static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalLeftOuterCorrelatedApply(m_mp, outputs, origin)),
			input, query, CUtils::PexprScalarConstBool(m_mp, true));
	}
	// A row Join also projects prior deferred values: preserve their demand.
	outputs->AddRef();
	CExpression *query = (*value)[0];
	query->AddRef();
	value->Release();
	const BOOL independent = 0 == query->DeriveOuterReferences()->Size();
	const BOOL single = independent && query->DeriveMaxCard().Ull() <= 1;
	// Keep a fallible cardinality check inside the demanded scalar SubPlan.
	// Require a direct implementation even if no DSL candidate survives.
	if (independent && !single && GPOS_FTRACE(EopttracePreserveOpsForDSL) &&
		GPOPT_FENABLED_XFORM(CXform::ExfImplementMaxOneRow) &&
		GPOPT_FENABLED_XFORM(CXform::ExfDSLRuleMaxOneRow) &&
		COptCtxt::PoctxtFromTLS()->GetCostModel()->Ecmt() == ICostModel::EcmtPG)
	{
		auto *engine = CDSLRuleEngine::Instance();
		if (engine && engine->FHasEnabledCBORuleForRoot(COperator::EopLogicalMaxOneRow) &&
			dslproperties::FQueryDemandInsensitive(query))
			query = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CLogicalMaxOneRow(m_mp), query);
	}
	COperator *carrier = single &&
		dslproperties::FQueryDemandInsensitive(query) &&
		dslproperties::FDeferredColumnsProvablySafe(input, input->DeriveOutputColumns(), true)
		? static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalLeftOuterApply(
			m_mp, outputs, COperator::EopScalarSubquery))
		: static_cast<COperator *>(GPOS_NEW(m_mp) CLogicalLeftOuterCorrelatedApply(
			m_mp, outputs, COperator::EopScalarSubquery));
	return PexprBindApply(m_mp, carrier, input, query,
		CUtils::PexprScalarConstBool(m_mp, true));
}

// Lower a deferred EXISTS result to a nullable match marker. The one
// consumer must observe presence, never the raw NULL from an empty RHS.
CExpression *
CDSLInstantiator::PexprGroupedBind(CMemoryPool *mp, const CDSLRule *rule,
	CExpression *target)
{
	const auto *root = rule->PfragTgt()->PopRoot();
	if (root->UlChildren() != 1 || (*root)[0]->Edslop() != EdslopBind ||
		target->Arity() != 2 || !CDSLExprListUtils::FProjectList((*target)[1]))
		return nullptr;
	auto *binding = (*target)[0];
	if (binding->Pop()->Eopid() != COperator::EopLogicalLeftOuterCorrelatedApply ||
		binding->Arity() != 3 || !CUtils::FScalarConstTrue((*binding)[2]))
		return nullptr;
	const auto *apply = CLogicalApply::PopConvert(binding->Pop());
	const auto origin = apply->EopidOriginSubq();
	if ((origin != COperator::EopScalarSubqueryExists && origin != COperator::EopScalarSubqueryNotExists) ||
		apply->PdrgPcrInner()->Size() != 1)
		return nullptr;
	auto *marker = (*apply->PdrgPcrInner())[0];
	auto *outer = (*binding)[0];
	auto *inner = (*binding)[1];
	// Full evaluation must agree with the SubPlan's first-row demand.
	const auto *local = CLogical::PopConvert(target->Pop())->PcrsLocalUsed();
	if ((local && local->FMember(marker)) ||
		!dslproperties::FScalarTreeProvablyDeterministic((*target)[1]) ||
		!dslproperties::FQueryDemandInsensitive(inner) ||
		!dslproperties::FQueryDemandInsensitive(outer))
		return nullptr;
	CAutoRef<CColRefArray> keys(outer->DeriveOutputColumns()->Pdrgpcr(mp, true));
	if (!dslproperties::FGroupingIdentifiesInputRow(mp, outer, keys.Value()))
		return nullptr;

	std::vector<ULONG> path;
	auto *slot = (*target)[1];
	while (slot->Pop()->Eopid() != COperator::EopScalarIdent)
	{
		ULONG next = gpos::ulong_max;
		for (ULONG i = 0; i < slot->Arity(); ++i)
		{
			auto *child = (*slot)[i];
			if (!child->Pop()->FScalar()) return nullptr;
			if (!child->DeriveUsedColumns()->FMember(marker)) continue;
			if (next != gpos::ulong_max) return nullptr;
			next = i;
		}
		if (next == gpos::ulong_max) return nullptr;
		path.push_back(next);
		slot = (*slot)[next];
	}
	CAutoRef<CExpression> test(origin == COperator::EopScalarSubqueryExists
		? CUtils::PexprIsNotNull(mp, CUtils::PexprScalarIdent(mp, marker))
		: CUtils::PexprIsNull(mp, CUtils::PexprScalarIdent(mp, marker)));
	CAutoRef<CExpression> items(CDSLExprListUtils::PexprReplaceAt(mp, (*target)[1], path, test.Value()));
	if (!items.Value()) return nullptr;

	keys->Append(marker);
	outer->AddRef();
	inner->AddRef();
	auto *rows = CUtils::PexprLogicalApply<CLogicalLeftOuterApply>(
		mp, outer, inner, marker, COperator::EopScalarSubquery);
	CAutoRef<CExpression> grouped(CUtils::PexprLogicalGbAggGlobal(mp, keys.Reset(), rows,
		GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp))));
	if (!dslproperties::FGroupingKeysSafeForRewrite(mp, grouped.Value())) return nullptr;
	target->Pop()->AddRef();
	return GPOS_NEW(mp) CExpression(mp, target->Pop(), grouped.Reset(), items.Reset());
}

namespace
{
CExpression *
PexprCorrelatedExistence(CMemoryPool *mp, BOOL semi, CExpression *left,
						CExpression *right, CExpression *predicate)
{
	// The SubPlan must test ON as it reads rows, and stop at the first match.
	if (!CUtils::FScalarConstTrue(predicate))
		right = CUtils::PexprLogicalSelect(mp, right, predicate);
	else
		predicate->Release();
	if (0 == right->DeriveOutputColumns()->Size())
		right = CUtils::PexprAddProjection(mp, right, CUtils::PexprScalarConstBool(mp, true));
	CColRef *witness = right->DeriveOutputColumns()->PcrFirst();
	return semi
		? CUtils::PexprLogicalApply<CLogicalLeftSemiCorrelatedApply>(
			mp, left, right, witness, COperator::EopScalarSubqueryExists)
		: CUtils::PexprLogicalApply<CLogicalLeftAntiSemiCorrelatedApply>(
			mp, left, right, witness, COperator::EopScalarSubqueryNotExists);
}

COperator *
PopFreshRowApply(CMemoryPool *mp, BOOL outer, CExpression *left,
				 CExpression *right, CExpression *predicate)
{
	if (0 == right->DeriveOutputColumns()->Size()) return nullptr;
	const BOOL needsGroupBound = outer && right->DeriveMaxCard().Ull() > 1;
	if (needsGroupBound || 0 != right->DeriveOuterReferences()->Size())
	{
		if (!outer || 1 != right->DeriveOutputColumns()->Size() ||
			!CUtils::FScalarConstTrue(predicate) ||
			(needsGroupBound && !dslproperties::FAtMostOneDistinctGroup(mp, right)))
			return nullptr;
		// Eagerly exposing a scalar column also reads previously deferred values.
		if (left->DeriveOutputColumns()->ContainsAll(right->DeriveOuterReferences()) &&
			dslproperties::FQueryDemandInsensitive(right) &&
			dslproperties::FDeferredColumnsProvablySafe(left, left->DeriveOutputColumns(), true))
			return GPOS_NEW(mp) CLogicalLeftOuterApply(
				mp, right->DeriveOutputColumns()->Pdrgpcr(mp), COperator::EopScalarSubquery);
		if (needsGroupBound) return nullptr;
		return GPOS_NEW(mp) CLogicalLeftOuterCorrelatedApply(
			mp, right->DeriveOutputColumns()->Pdrgpcr(mp),
			COperator::EopScalarSubquery);
	}
	CColRefArray *inner = right->DeriveOutputColumns()->Pdrgpcr(mp);
	return outer
		? static_cast<COperator *>(GPOS_NEW(mp) CLogicalLeftOuterApply(mp, inner, COperator::EopSentinel))
		: static_cast<COperator *>(GPOS_NEW(mp) CLogicalInnerApply(mp, inner, COperator::EopSentinel));
}

BOOL
FRowApply(EDslOpKind kind)
{
	return EdslopInnerApply == kind || EdslopLeftOuterApply == kind;
}
}  // namespace

// A new ON can read more columns of the same inputs. In that case the
// unchanged children and correlation binding identify the original row Apply.
BOOL
CDSLInstantiator::FApplyCarrier(const CDSLOp *pop, const CDSLModel *model,
								const CExpression *left, const CExpression *right,
								CExpression **carrier) const
{
	const auto &symbols = *pop->Pdrgpsym();
	const auto kind = pop->Edslop();
	if (!m_prule->FUsesTypedBindings())
	{
		if (FRowApply(kind)) *carrier = model->PexprApplyCarrier(PsymResolve(symbols[0]));
		return true;
	}

	const CDSLSymbol *ports[] = {PsymResolve(symbols[1]), PsymResolve(symbols[2]),
								 PsymResolve(symbols[3])};
	BOOL found = false;
	const auto visit = [&](const auto &self, const CDSLOp *source) -> BOOL {
		const auto *slots = source->Pdrgpsym();
		if (slots && 4 == slots->Size() &&
			(kind == source->Edslop() || (FRowApply(kind) && FRowApply(source->Edslop()))))
		{
			CExpression *candidate = model->PexprApplyCarrier((*slots)[0]);
			if (candidate)
			{
				found = true;
				const BOOL sameScopes = (*slots)[1] == ports[0] && (*slots)[2] == ports[1];
				const BOOL sameInputs = FRowApply(kind) && kind == source->Edslop() &&
					(*candidate)[0] == left && (*candidate)[1] == right;
				if ((*slots)[3] == ports[2] && (sameScopes || sameInputs))
				{
					if (*carrier && (!(*carrier)->Pop()->Matches(candidate->Pop()) ||
						CLogicalApply::PopConvert((*carrier)->Pop())->EopidOriginSubq() !=
						CLogicalApply::PopConvert(candidate->Pop())->EopidOriginSubq()))
						return false;
					*carrier = candidate;
				}
			}
		}
		for (ULONG i = 0; i < source->UlChildren(); ++i)
			if (!self(self, (*source)[i])) return false;
		return true;
	};
	return visit(visit, m_prule->PfragSrc()->PopRoot()) && (!found || *carrier);
}

COperator *
CDSLInstantiator::PopRemapApply(const CDSLOp *pop, const CDSLModel *model,
								CExpression *carrier, CExpression *left, CExpression *right,
								CExpression *predicate) const
{
	const BOOL row = FRowApply(pop->Edslop());
	const BOOL inner = EdslopInnerApply == pop->Edslop();
	auto *source = CLogicalApply::PopConvert(carrier->Pop());
	auto *columns = source->PdrgPcrInner();
	const auto origin = source->EopidOriginSubq();
	const BOOL ordinary = !row && !columns && !source->FCorrelated() &&
		COperator::EopSentinel == origin;
	CAutoRef<CColRefArray> mapped(columns ?
		PdrgpcrMapToTarget((*pop)[1], right, columns, model) : nullptr);
	if (!ordinary && (!mapped.Value() || (row && 0 == mapped->Size()))) return nullptr;

	// Inner correlated Apply with TRUE is translated as an existence test.
	// It cannot expose the scalar output of a left outer SubPlan.
	if (inner && COperator::EopLogicalLeftOuterCorrelatedApply == source->Eopid() &&
		CUtils::FScalarConstTrue(predicate)) return nullptr;

	// A local rewrite cannot replace the executor's scalar cardinality check.
	if (row && source->FCorrelated() &&
		dslproperties::FScalarSubplanMayReturnMany(m_mp, (*carrier)[1]) &&
		(left != (*carrier)[0] || right != (*carrier)[1] || !mapped->Equals(columns) ||
		 (inner && CUtils::FScalarConstTrue((*carrier)[2]) != CUtils::FScalarConstTrue(predicate)) ||
		 !FSameSubplanPredicate(m_mp, (*carrier)[2], predicate)))
		return nullptr;

	if (!row)
	{
		// Native remapping represents unchanged columns by absent entries.
		CAutoRef<UlongToColRefMap> mapping(GPOS_NEW(m_mp) UlongToColRefMap(m_mp));
		for (ULONG i = 0; columns && i < columns->Size(); ++i)
		{
			ULONG id = (*columns)[i]->Id();
			if ((*columns)[i] != (*mapped)[i] && !mapping->Find(&id))
				mapping->Insert(GPOS_NEW(m_mp) ULONG(id), (*mapped)[i]);
		}
		return source->PopCopyWithRemappedColumns(m_mp, mapping.Value(), false);
	}
	if (inner)
	{
		if (source->FCorrelated()) return GPOS_NEW(m_mp) CLogicalInnerCorrelatedApply(m_mp, mapped.Reset(), origin);
		return GPOS_NEW(m_mp) CLogicalInnerApply(m_mp, mapped.Reset(), origin);
	}
	if (source->FCorrelated()) return GPOS_NEW(m_mp) CLogicalLeftOuterCorrelatedApply(m_mp, mapped.Reset(), origin);
	return GPOS_NEW(m_mp) CLogicalLeftOuterApply(m_mp, mapped.Reset(), origin);
}

CExpression *
CDSLInstantiator::PexprBuildApply(const CDSLOp *pop, const CDSLModel *model,
								  CExpression *left, CExpression *right, CExpression *on) const
{
	CAutoRef<CExpression> lhs(left), rhs(right), predicate(on);
	const auto kind = pop->Edslop();
	const BOOL semi = EdslopSemiApply == kind;
	const BOOL existential = semi || EdslopAntiApply == kind;
	if (!on && existential)
	{
		// EXISTS must not evaluate unused SELECT items. Keep a witness for the executor.
		CAutoRef<CExpression> demanded(CUtils::PexprExistentialInput(m_mp, right));
		if (!dslproperties::FExistenceInputProvablySafe(demanded.Value(), true))
			return PexprCorrelatedExistence(m_mp, semi, lhs.Reset(), demanded.Reset(),
				CUtils::PexprScalarConstBool(m_mp, true));
		auto *witness = demanded->DeriveOutputColumns()->PcrFirst();
		return semi
			? CUtils::PexprLogicalApply<CLogicalLeftSemiApply>(m_mp, lhs.Reset(),
					demanded.Reset(), witness, COperator::EopScalarSubqueryExists)
			: CUtils::PexprLogicalApply<CLogicalLeftAntiSemiApply>(m_mp, lhs.Reset(),
					demanded.Reset(), witness, COperator::EopScalarSubqueryNotExists);
	}

	// Check RHS references before a correlated existence plan folds ON into
	// the inner Select. That fold introduces additional, local references.
	if (on)
	{
		const auto *expected = PdrgpcrResolveCols(PsymResolve((*pop->Pdrgpsym())[3]), model);
		if (!expected) return nullptr;
		const auto *outputs = left->DeriveOutputColumns();
		CColRefSetIter refs(*right->DeriveOuterReferences());
		ULONG i = 0;
		while (refs.Advance())
			if (outputs->FMember(refs.Pcr()) &&
				(i == expected->Size() || refs.Pcr() != (*expected)[i++])) return nullptr;
		if (expected->Size() != i) return nullptr;
	}

	CExpression *carrier = nullptr;
	if (!on)
		predicate = CUtils::PexprScalarConstBool(m_mp, true);
	else if (!FApplyCarrier(pop, model, left, right, &carrier))
		return nullptr;

	if (EdslopAntiApplyNotIn == kind)
	{
		// ALL evaluates the left argument outside the RHS and reads one output.
		auto *column = dslinstantiator::PcrQuantifiedColumn(on, right);
		if (!column || !dslproperties::FQueryDemandInsensitive(on) ||
			!dslproperties::FQueryDemandInsensitive(right)) return nullptr;
		BOOL correlated = right->HasOuterRefs();
		if (carrier)
		{
			auto *source = CLogicalApply::PopConvert(carrier->Pop());
			auto *cols = source->PdrgPcrInner();
			if (!cols || 1 != cols->Size() ||
				COperator::EopScalarSubqueryAll != source->EopidOriginSubq()) return nullptr;
			CAutoRef<CColRefArray> mapped(PdrgpcrMapToTarget((*pop)[1], right, cols, model));
			if (!mapped.Value() || 1 != mapped->Size() || column != (*mapped)[0]) return nullptr;
			correlated = correlated || source->FCorrelated();
		}
		return dslinstantiator::PexprAllApply(m_mp, lhs.Reset(), rhs.Reset(),
			predicate.Reset(), column, correlated);
	}

	COperator *op = nullptr;
	if (carrier)
		op = PopRemapApply(pop, model, carrier, left, right, on);
	else if (existential)
	{
		if (!dslproperties::FQueryDemandInsensitive(on) ||
			!dslproperties::FQueryDemandInsensitive(right))
			return PexprCorrelatedExistence(m_mp, semi, lhs.Reset(), rhs.Reset(), predicate.Reset());
		if (semi) op = GPOS_NEW(m_mp) CLogicalLeftSemiApply(m_mp);
		else op = GPOS_NEW(m_mp) CLogicalLeftAntiSemiApply(m_mp);
	}
	else
		op = PopFreshRowApply(m_mp, EdslopLeftOuterApply == kind, left, right, predicate.Value());
	if (!op) return nullptr;

	return GPOS_NEW(m_mp) CExpression(m_mp, op, lhs.Reset(), rhs.Reset(), predicate.Reset());
}
