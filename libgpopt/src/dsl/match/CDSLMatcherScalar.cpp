#include "gpopt/dsl/CDSLMatcher.h"

#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/dsl/CDSLExprListUtils.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CScalarCmp.h"
#include "gpopt/operators/CScalarIdent.h"
#include "gpopt/operators/CScalarProjectElement.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarSubqueryExists.h"
#include "gpopt/operators/CScalarSubquery.h"
#include "gpopt/operators/CScalarSubqueryQuantified.h"
#include "gpos/common/CAutoRef.h"

using namespace gpopt;

namespace
{
BOOL FMatchExpressionBinding(CMemoryPool *mp, const CDSLRule *rule,
	const CDSLSymbol *symbol, CExpression *expression, CDSLModel *model, ULONG depth = 0);

BOOL
FMatchConjunctionPartition(CMemoryPool *mp, const CDSLRule *rule,
	const CDSLExpressionDefinitions::CDefinition *definition,
	CExpression *expression, CDSLModel *model, ULONG depth)
{
	CDSLConstraintChecker checker(mp);
	auto tryPartition = [&](CExpression *first, CExpression *second) {
		CDSLModel *trial = GPOS_NEW(mp) CDSLModel(mp);
		const BOOL matched = model->FCopyExpressionBindingsTo(trial) &&
			FMatchExpressionBinding(mp, rule, definition->PsymOperand(0), first, trial, depth + 1) &&
			FMatchExpressionBinding(mp, rule, definition->PsymOperand(1), second, trial, depth + 1) &&
			checker.FCheckCapturedScalarProperties(rule, trial, model) &&
			trial->FCopyExpressionBindingsTo(model);
		trial->Release();
		return matched;
	};
	// Equality guards classify each leaf; complete coverage is checked after grouping.
	for (ULONG c = 0; c < rule->Pdrgpcon()->Size(); ++c)
	{
		const auto *constraint = (*rule->Pdrgpcon())[c];
		if (EdslconCorrelationEquality != constraint->Edslcon()) continue;
		const auto *key = rule->Pexprdefs()->PsymRefRoot((*constraint->Pdrgpsym())[0]);
		ULONG side = key == definition->PsymOperand(0) ? 0 : 1;
		if (key != definition->PsymOperand(side)) continue;
		// For two opaque captures only a swap adds to the ordered match below.
		// Keep trial order when another guard can propose a different partition.
		if (2 == expression->Arity() && !CPredicateUtils::FAnd((*expression)[0]) &&
			!CPredicateUtils::FAnd((*expression)[1]) &&
			!rule->Pexprdefs()->Pdef(definition->PsymOperand(0)) &&
			!rule->Pexprdefs()->Pdef(definition->PsymOperand(1)))
		{
			ULONG next = c + 1;
			while (next < rule->Pdrgpcon()->Size() &&
				   EdslconCorrelationEquality != (*rule->Pdrgpcon())[next]->Edslcon())
				++next;
			if (next == rule->Pdrgpcon()->Size())
			{
				auto isKey = [&](ULONG i) {
					return checker.FCorrelationEqualityConjunct(
						rule, constraint, key, (*expression)[i], model);
				};
				return isKey(1 - side) && !isKey(side) &&
					tryPartition((*expression)[1], (*expression)[0]);
			}
		}
		CExpressionArray *conjuncts = CPredicateUtils::PdrgpexprConjuncts(mp, expression);
		CExpressionArray *parts[2] = {GPOS_NEW(mp) CExpressionArray(mp),
			GPOS_NEW(mp) CExpressionArray(mp)};
		for (ULONG i = 0; i < conjuncts->Size(); ++i)
		{
			CExpression *child = (*conjuncts)[i];
			const BOOL selected = checker.FCorrelationEqualityConjunct(
				rule, constraint, key, child, model);
			child->AddRef();
			parts[selected ? side : 1 - side]->Append(child);
		}
		conjuncts->Release();
		if (0 == parts[0]->Size() || 0 == parts[1]->Size())
		{
			parts[0]->Release(); parts[1]->Release();
			continue;
		}
		CExpression *captures[2];
		for (ULONG i = 0; i < 2; ++i)
		{
			// Keep repeated occurrences; predicate simplification would change the capture.
			if (1 == parts[i]->Size())
			{
				captures[i] = (*parts[i])[0]; captures[i]->AddRef(); parts[i]->Release();
			}
			else captures[i] = CUtils::PexprScalarBoolOp(mp, CScalarBoolOp::EboolopAnd, parts[i]);
		}
		const BOOL matched = tryPartition(captures[0], captures[1]);
		captures[0]->Release();
		captures[1]->Release();
		if (matched) return true;
	}
	return false;
}

// Match the singleton vector that FBindColumn would publish, without allocating it.
BOOL
FSameColumn(const CColRefArray *columns, const CColRef *column)
{
	return columns->Size() == 1 && *(*columns)[0] == *column;
}

// Shared by the full matcher and the Context walk before it copies bindings.
// Unknown or multi-representation heads still go through the full matcher.
BOOL
FScalarHeadMatches(EDslExpressionKind kind, CExpression *expr)
{
	const auto op = expr->Pop()->Eopid();
	switch (kind)
	{
		case EdslexprAnd: return CPredicateUtils::FAnd(expr);
		case EdslexprOr: return CPredicateUtils::FOr(expr);
		case EdslexprColumn: return op == COperator::EopScalarIdent && expr->Arity() == 0;
		case EdslexprScalarSubquery: return op == COperator::EopScalarSubquery && expr->Arity() == 1;
		case EdslexprExists: return op == COperator::EopScalarSubqueryExists && expr->Arity() == 1;
		case EdslexprAny: return op == COperator::EopScalarSubqueryAny && expr->Arity() == 2;
		case EdslexprAll: return op == COperator::EopScalarSubqueryAll && expr->Arity() == 2;
		case EdslexprCase: return op == COperator::EopScalarIf && expr->Arity() == 3;
		case EdslexprCompare: return op == COperator::EopScalarCmp && expr->Arity() == 2;
		case EdslexprNot:
			return expr->Arity() == 1 && (op == COperator::EopScalarSubqueryNotExists ||
				CUtils::FScalarBoolOp(expr, CScalarBoolOp::EboolopNot));
		default: return true;
	}
}

BOOL
FMatchScalarContext(CMemoryPool *mp, const CDSLRule *rule,
	const CDSLSymbol *root_symbol, const CDSLSymbol *hole,
	const CDSLExpressionDefinitions::CDefinition *pattern, CExpression *root,
	CExpression *candidate, std::vector<ULONG> *path, CDSLModel *model, ULONG depth)
{
	GPOS_CHECK_STACK_SIZE;
	if (!candidate->Pop()->FScalar()) return false;
	if ((!pattern || FScalarHeadMatches(pattern->Edslexpr(), candidate)) &&
		CDSLMatchView::FScalarValue(candidate))
	{
		if (pattern && pattern->Edslexpr() == EdslexprColumn)
		{
			const auto *bound = model->PdrgpcrAttrs(pattern->PsymOperand(0));
			if (bound && !FSameColumn(bound, CScalarIdent::PopConvert(candidate->Pop())->Pcr()))
				return false;  // A scalar identifier has no children.
		}
		// A failed structural candidate must not bind symbols used by its next
		// sibling. Only scalar bindings participate, never Cascades search state.
		CDSLModel *trial = GPOS_NEW(mp) CDSLModel(mp);
		BOOL matched = model->FCopyExpressionBindingsTo(trial) &&
			FMatchExpressionBinding(mp, rule, hole, candidate, trial, depth) &&
			CDSLConstraintChecker(mp).FCheckCapturedScalarProperties(rule, trial, model);
		if (matched)
		{
			CDSLScalarContext *context = GPOS_NEW(mp) CDSLScalarContext(root, *path);
			matched = trial->FBindScalarContext(root_symbol, context) &&
				trial->FCopyExpressionBindingsTo(model);
			context->Release();
		}
		trial->Release();
		if (matched) return true;
	}
	// Choose the first structural candidate satisfying its captured scalar guards.
	// Cross-symbol constraints still run after the complete source match.
	for (ULONG i = 0; i < candidate->Arity(); ++i)
	{
		path->push_back(i);
		const BOOL matched = FMatchScalarContext(mp, rule, root_symbol, hole,
			pattern, root, (*candidate)[i], path, model, depth);
		path->pop_back();
		if (matched) return true;
	}
	return false;
}

// Rebinding a captured sequence compares its ordered expressions, not the
// temporary vector allocated by a matcher. Keep the original model artifact.
BOOL
FBindCapturedExpressions(const CDSLSymbol *symbol, CExpressionArray *values, CDSLModel *model)
{
	if (nullptr == values) return false;
	const auto *existing = static_cast<CExpressionArray *>(model->PvalLookup(symbol));
	if (nullptr == existing) return model->FBind(symbol, values);
	if (existing->Size() != values->Size()) return false;
	for (ULONG i = 0; i < existing->Size(); ++i)
		if (!CDSLMatchView::FSameCapturedExpression((*existing)[i], (*values)[i])) return false;
	return true;
}

// Empty project lists have no backing child array. A slice still binds an
// explicit empty list, so Args() and Item() can check the end of a sequence.
CExpressionArray *
PdrgpexprSlice(CMemoryPool *mp, const CExpressionArray *children, ULONG begin, ULONG end)
{
	auto *items = GPOS_NEW(mp) CExpressionArray(mp);
	for (ULONG i = begin; i < end; ++i)
	{
		(*children)[i]->AddRef();
		items->Append((*children)[i]);
	}
	return items;
}

CExpression *
PexprProjectSlice(CMemoryPool *mp, CExpression *list, ULONG begin, ULONG end)
{
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp),
		PdrgpexprSlice(mp, list->PdrgPexpr(), begin, end));
}

BOOL
FBindColumn(CMemoryPool *mp, CDSLModel *model, const CDSLSymbol *symbol, const CColRef *column)
{
	GPOS_ASSERT(EdslsymAttrs == symbol->Esymkind());
	if (const auto *bound = model->PdrgpcrAttrs(symbol)) return FSameColumn(bound, column);
	CAutoRef<CColRefArray> columns(GPOS_NEW(mp) CColRefArray(mp));
	columns.Value()->Append(const_cast<CColRef *>(column));
	return model->FBind(symbol, columns.Value());
}

BOOL
FBindCallHead(CDSLModel *model, const CDSLSymbol *head, CExpression *expression)
{
	const auto *bound = static_cast<CExpression *>(model->PvalLookup(head));
	return bound ? CDSLMatchView::FSameCallHead(bound, expression) : model->FBind(head, expression);
}

BOOL
FMatchValueArguments(CMemoryPool *mp, const CDSLRule *rule,
	const CDSLSymbol *symbol, CExpressionArray *arguments, CDSLModel *model, ULONG depth)
{
	const auto *definitions = rule->Pexprdefs();
	GPOS_CHECK_STACK_SIZE;
	if (depth > definitions->UlDefinitions())
		return false;
	for (ULONG i = 0; i < arguments->Size(); ++i)
		if (!CDSLMatchView::FScalarValue((*arguments)[i])) return false;
	if (!FBindCapturedExpressions(symbol, arguments, model)) return false;
	const auto *def = definitions->Pdef(symbol);
	if (nullptr == def)
		return true;
	if (CDSLExpressionDefinitions::EMatch != def->Binding() || EdslexprArgs != def->Edslexpr())
		return false;
	if (0 == def->Arity()) return 0 == arguments->Size();
	if (0 == arguments->Size()) return false;
	CAutoRef<CExpressionArray> tail(PdrgpexprSlice(mp, arguments, 1, arguments->Size()));
	return FMatchExpressionBinding(mp, rule, def->PsymOperand(0), (*arguments)[0], model, depth + 1) &&
		FMatchValueArguments(mp, rule, def->PsymOperand(1), tail.Value(), model, depth + 1);
}

BOOL
FMatchProjectList(CMemoryPool *mp, const CDSLRule *rule, const CDSLExpressionDefinitions::CDefinition *def,
				  CExpression *expression, CDSLModel *model, ULONG depth)
{
	if (EdslexprConcat == def->Edslexpr())
	{
		// Reject impossible Item suffixes before copying the model and both lists.
		const auto *suffixDef = rule->Pexprdefs()->Pdef(def->PsymOperand(1));
		const BOOL item = suffixDef && suffixDef->Edslexpr() == EdslexprItem;
		const auto *output = item && suffixDef->Arity() ? model->PdrgpcrAttrs(suffixDef->PsymOperand(1)) : nullptr;
		for (ULONG cut = 0; cut <= expression->Arity(); ++cut)
		{
			if (item && (suffixDef->Arity() == 0) != (cut == expression->Arity())) continue;
			if (output && !FSameColumn(output, CScalarProjectElement::PopConvert((*expression)[cut]->Pop())->Pcr()))
				continue;
			CAutoRef<CExpression> prefix(PexprProjectSlice(mp, expression, 0, cut));
			CAutoRef<CExpression> suffix(PexprProjectSlice(mp, expression, cut, expression->Arity()));
			CAutoRef<CDSLModel> trial(GPOS_NEW(mp) CDSLModel(mp));
			if (model->FCopyExpressionBindingsTo(trial.Value()) &&
				FMatchExpressionBinding(mp, rule, def->PsymOperand(0), prefix.Value(), trial.Value(), depth + 1) &&
				FMatchExpressionBinding(mp, rule, def->PsymOperand(1), suffix.Value(), trial.Value(), depth + 1) &&
				CDSLConstraintChecker(mp).FCheckCapturedScalarProperties(rule, trial.Value(), model) &&
				trial.Value()->FCopyExpressionBindingsTo(model))
				return true;
		}
		return false;
	}
	GPOS_ASSERT(EdslexprItem == def->Edslexpr());
	if (COperator::EopScalarProjectList != expression->Pop()->Eopid())
		return false;
	if (0 == def->Arity())
		return 0 == expression->Arity();
	if (0 == expression->Arity() ||
		!CDSLExprListUtils::FTypedProjectElement((*expression)[0]))
		return false;
	CExpression *head = (*expression)[0];
	// Item exposes the value/output pair for reconstruction, unlike an
	// opaque list capture. Require its constructor's exact type contract.
	if (CScalarProjectElement::PopConvert(head->Pop())->Pcr()->TypeModifier() !=
		CDSLMatchView::ScalarValueTypeModifier((*head)[0]))
		return false;
	if (!FBindColumn(mp, model, def->PsymOperand(1), CScalarProjectElement::PopConvert(head->Pop())->Pcr()))
		return false;
	CAutoRef<CExpression> tail(PexprProjectSlice(mp, expression, 1, expression->Arity()));
	return FMatchExpressionBinding(mp, rule, def->PsymOperand(0), (*head)[0], model, depth + 1) &&
		FMatchExpressionBinding(mp, rule, def->PsymOperand(2), tail.Value(), model, depth + 1);
}

// The same scalar occurrence must consume the fresh Bind column on the same row.
BOOL
FDeferredContext(const CDSLRule *rule, const CDSLSymbol *predicate)
{
	const auto *src = rule->PfragSrc()->PopRoot();
	const auto *dst = rule->PfragTgt()->PopRoot();
	if ((src->Edslop() != EdslopFilter && src->Edslop() != EdslopCompute) ||
		src->Edslop() != dst->Edslop() || (*src)[0]->Edslop() != EdslopInput ||
		(*dst)[0]->Edslop() != EdslopBind)
		return false;
	const auto *bind = (*dst)[0];
	const auto *original = (*src)[0];
	const auto *input = (*bind)[0];
	if (input->Edslop() != EdslopInput ||
		rule->PsymBindingOrigin((*input->Pdrgpsym())[0]) != (*original->Pdrgpsym())[0])
		return false;
	const auto *defs = rule->Pexprdefs();
	const auto *value = rule->PsymBindingOrigin((*bind->Pdrgpsym())[0]);
	const auto *capture = defs->Pdef(value);
	const auto *context = defs->Pdef((*src->Pdrgpsym())[0]);
	const auto *plug = defs->Pdef((*dst->Pdrgpsym())[0]);
	if (!capture || capture->Edslexpr() != EdslexprBoolValue || capture->PsymOperand(0) != predicate ||
		!context || context->Edslexpr() != EdslexprContext || context->PsymOperand(0) != value ||
		!plug || plug->Edslexpr() != EdslexprContext || plug->Binding() != CDSLExpressionDefinitions::EBuild ||
		plug->PsymOperand(0) != context->PsymOutput())
		return false;
	const auto *column = defs->Pdef(plug->PsymOperand(1));
	return column && column->Binding() == CDSLExpressionDefinitions::EBuild &&
		column->Edslexpr() == EdslexprColumn &&
		column->PsymOperand(0) == (*bind->Pdrgpsym())[1];
}

// A fallible row filter must see the same prefix before ANY/ALL stops.
// VALUES retains its tuple order and a scalar aggregate emits one row.
BOOL
FDeferredGuard(CExpression *query)
{
	if (query->Pop()->Eopid() != COperator::EopLogicalSelect || query->Arity() != 2)
		return false;
	CExpression *input = (*query)[0], *guard = (*query)[1];
	const auto *local = input->DeriveOutputColumns();
	const auto *used = guard->DeriveUsedColumns();
	if (local->ContainsAll(used) || guard->DeriveHasSubquery() ||
		!dslproperties::FScalarTreeProvablyDeterministic(guard))
		return false;
	const BOOL perRow = !used->IsDisjoint(local);
	// A scan can change row order. Only a one-time qual is independent of it.
	if (input->Pop()->Eopid() == COperator::EopLogicalGet) return !perRow;
	// Splitting a conjunction can move a fallible conjunct ahead of another.
	if (perRow && CPredicateUtils::FAnd(guard)) return false;
	if (input->Pop()->Eopid() == COperator::EopLogicalConstTableGet)
		return dslproperties::UllRowBound(input) > 0;
	if (input->Pop()->Eopid() != COperator::EopLogicalGbAgg || input->Arity() != 2)
		return false;
	const auto *agg = CLogicalGbAgg::PopConvert(input->Pop());
	return agg->FGlobal() && !agg->FGeneratesDuplicates() && !agg->Pdrgpcr()->Size() &&
		(*input)[1]->Arity() > 0;
}

BOOL
FMatchExpressionBinding(CMemoryPool *mp, const CDSLRule *rule,
					   const CDSLSymbol *symbol, CExpression *expression,
					   CDSLModel *model, ULONG depth)
{
	const auto *definitions = rule->Pexprdefs();
	GPOS_CHECK_STACK_SIZE;
	if (nullptr == expression || depth > definitions->UlDefinitions() ||
		(EdslsymScalar == symbol->Esymkind() && !CDSLMatchView::FScalarValue(expression)) ||
		((EdslsymExpr == symbol->Esymkind() || EdslsymWindow == symbol->Esymkind()) &&
		 !CDSLExprListUtils::FTypedProjectList(expression)))
	{
		return false;
	}
	if (EdslsymFunc == symbol->Esymkind())
	{
		CExpressionArray *functions = CDSLExprListUtils::PdrgpexprFunctions(mp, expression);
		const BOOL matched = FBindCapturedExpressions(symbol, functions, model);
		CRefCount::SafeRelease(functions);
		if (!matched) return false;
	}
	else
	{
		CExpression *existing = static_cast<CExpression *>(model->PvalLookup(symbol));
		if (nullptr == existing)
		{
			if (!model->FBind(symbol, expression)) return false;
		}
		else if ((existing != expression && EdslsymPred == symbol->Esymkind() &&
				  !CDSLMatchView::FBooleanValue(expression)) ||
				 !CDSLMatchView::FSameCapturedExpression(existing, expression))
			return false;
	}
	const auto *def = definitions->Pdef(symbol);
	// Legacy observations are validated by the constraint checker, not patterns.
	if (nullptr == def || CDSLExpressionDefinitions::ELegacy == def->Binding())
	{
		// Opaque captures retain the complete tree, including subqueries. Only
		// explicit constructors decompose it; movement still needs the rule's
		// dependency and safety checks. A list capture must remain typed.
		return EdslsymTable == symbol->Esymkind() ||
			(EdslsymPred == symbol->Esymkind() && expression->Pop()->FScalar()) ||
			EdslsymScalar == symbol->Esymkind() || EdslsymExpr == symbol->Esymkind() ||
			EdslsymWindow == symbol->Esymkind() || EdslsymFunc == symbol->Esymkind() ||
			!expression->DeriveHasSubquery();
	}
	if (CDSLExpressionDefinitions::EMatch != def->Binding() ||
		!FScalarHeadMatches(def->Edslexpr(), expression))
		return false;
	if (EdslexprConcat == def->Edslexpr() || EdslexprItem == def->Edslexpr())
		return FMatchProjectList(mp, rule, def, expression, model, depth);
	if (EdslexprContext == def->Edslexpr())
	{
		const CDSLSymbol *hole = def->PsymOperand(0);
		if (!expression->Pop()->FScalar() ||
			(definitions->RequiredSubquery(hole) != CDSLExpressionDefinitions::EsqNone && !expression->DeriveHasSubquery()))
			return false;
		// Boolean conversions check types without consuming a tree level.
		const auto *pattern = definitions->Pdef(hole);
		while (pattern && pattern->Binding() == CDSLExpressionDefinitions::EMatch &&
			   (pattern->Edslexpr() == EdslexprBoolValue || pattern->Edslexpr() == EdslexprValueBool))
			pattern = definitions->Pdef(pattern->PsymOperand(0));
		if (pattern && pattern->Binding() != CDSLExpressionDefinitions::EMatch) pattern = nullptr;
		std::vector<ULONG> path;
		return FMatchScalarContext(mp, rule, symbol, hole, pattern,
			expression, expression, &path, model, depth + 1);
	}
	if (EdslexprNot == def->Edslexpr() &&
		COperator::EopScalarSubqueryNotExists == expression->Pop()->Eopid())
	{
		// Native NOT EXISTS is the compact representation of Not(Exists(q)).
		(*expression)[0]->AddRef();
		CExpression *exists = GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarSubqueryExists(mp), (*expression)[0]);
		const BOOL matched = FMatchExpressionBinding(mp, rule,
			def->PsymOperand(0), exists, model, depth + 1);
		exists->Release();
		return matched;
	}
	if (EdslexprExists == def->Edslexpr())
	{
		// Capture the complete native query, not its base tables or a flattened
		// view. Correlated column references and demand-sensitive operators stay.
		return (*expression)[0]->Pop()->FLogical() &&
			FMatchExpressionBinding(mp, rule, def->PsymOperand(0),
				(*expression)[0], model, depth + 1);
	}
	if (EdslexprCall == def->Edslexpr() || EdslexprCompare == def->Edslexpr())
	{
		// Compare lowers to a total predicate head. Immutable alone does not
		// establish error freedom; other heads use ValueBool(Call(...)).
		// Do not require total arguments: their errors remain in the model.
		if (!CDSLMatchView::FScalarCall(expression) ||
			(EdslexprCompare == def->Edslexpr() &&
			 !CDSLMatchView::FCompareOperator(
				 CScalarCmp::PopConvert(expression->Pop())->MdIdOp()))) return false;
		if (!FBindCallHead(model, def->PsymOperand(0), expression)) return false;
		CAutoRef<CExpressionArray> arguments(PdrgpexprSlice(mp, expression->PdrgPexpr(), 0, expression->Arity()));
		return FMatchValueArguments(mp, rule, def->PsymOperand(1), arguments.Value(), model, depth + 1);
	}
	if (EdslexprColumn == def->Edslexpr())
	{
		return FBindColumn(mp, model, def->PsymOperand(0), CScalarIdent::PopConvert(expression->Pop())->Pcr());
	}
	if (EdslexprScalarSubquery == def->Edslexpr())
	{
		const auto *op = CScalarSubquery::PopConvert(expression->Pop());
		if (op->FGeneratedByExist() || op->FGeneratedByQuantified() ||
			!CDSLMatchView::FSelectedSubqueryInput((*expression)[0], op->Pcr())) return false;
		return FBindColumn(mp, model, def->PsymOperand(0), op->Pcr()) &&
			FMatchExpressionBinding(mp, rule, def->PsymOperand(1), (*expression)[0], model, depth + 1);
	}
	if (EdslexprAny == def->Edslexpr() || EdslexprAll == def->Edslexpr())
	{
		CAutoRef<CExpressionArray> arguments(PdrgpexprSlice(mp, expression->PdrgPexpr(), 1, 2));
		const auto *comparison = CScalarSubqueryQuantified::PopConvert(expression->Pop());
		// Compare and quantified comparisons bind the same typed call head.
		CAutoRef<CExpression> head(CDSLMatchView::PexprQuantifiedComparison(mp, expression));
		CExpression *query = (*expression)[0];
		// The deferred guard stays in the SubPlan. Require totality
		// of its child and the comparison argument, and bind the original RHS.
		CExpression *demandInput = FDeferredGuard(query) && FDeferredContext(rule, symbol)
			? (*query)[0] : query;
		return CDSLMatchView::FQuantifiedInputs(expression, demandInput, arguments.Value(), comparison->Pcr()) &&
			FBindCallHead(model, def->PsymOperand(0), head.Value()) &&
			FBindColumn(mp, model, def->PsymOperand(2), comparison->Pcr()) &&
			FMatchValueArguments(mp, rule, def->PsymOperand(1), arguments.Value(), model, depth + 1) &&
			FMatchExpressionBinding(mp, rule, def->PsymOperand(3), query, model, depth + 1);
	}
	if (EdslexprBoolValue == def->Edslexpr() || EdslexprValueBool == def->Edslexpr())
	{
		// PostgreSQL Boolean values already are nullable scalar expressions.
		// Do not turn UNKNOWN into the filter-only "not true" interpretation.
		return IMDType::EtiBool == COptCtxt::PoctxtFromTLS()->Pmda()->RetrieveType(
			CScalar::PopConvert(expression->Pop())->MdidType())->GetDatumType() &&
			FMatchExpressionBinding(mp, rule, def->PsymOperand(0), expression, model, depth + 1);
	}
	if (EdslexprCase == def->Edslexpr())
	{
		const auto *result = CScalar::PopConvert(expression->Pop());
		for (ULONG i = 1; i < 3; ++i)
			if (!CDSLMatchView::FScalarValue((*expression)[i]) ||
				!result->MdidType()->Equals(CScalar::PopConvert((*expression)[i]->Pop())->MdidType()))
				return false;
		if (!CDSLMatchView::FBooleanValue((*expression)[0]))
			return false;
		for (ULONG i = 0; i < 3; ++i)
			if (!FMatchExpressionBinding(mp, rule, def->PsymOperand(i),
				(*expression)[i], model, depth + 1))
				return false;
		return true;
	}
	if (EdslexprNullSafeEq == def->Edslexpr())
	{
		CColRefArray *left = nullptr;
		CColRefArray *right = nullptr;
		if (!CDSLMatchView::FNullSafeEqColumns(mp, expression, &left, &right))
			return false;
		const BOOL matched = model->FBind(def->PsymOperand(0), left) &&
			model->FBind(def->PsymOperand(1), right);
		left->Release();
		right->Release();
		return matched;
	}
	// Key partitions capture occurrences; they do not reassociate the complete ON.
	if (EdslexprAnd == def->Edslexpr() && CPredicateUtils::FAnd(expression) &&
		FMatchConjunctionPartition(mp, rule, def, expression, model, depth)) return true;
	if ((EdslexprAnd == def->Edslexpr() || EdslexprOr == def->Edslexpr()) &&
		2 < expression->Arity() && CUtils::FScalarBoolOp(expression,
			EdslexprAnd == def->Edslexpr() ? CScalarBoolOp::EboolopAnd : CScalarBoolOp::EboolopOr))
	{
		// Expose a flat native Boolean as (ordered prefix, last operand).
		// Only the audited total/repeatable domain admits this association;
		// opaque, error-producing or volatile children retain exact matching.
		if (!dslproperties::FQueryDemandInsensitive(expression)) return false;
		auto *children = PdrgpexprSlice(mp, expression->PdrgPexpr(), 0, expression->Arity() - 1);
		expression->Pop()->AddRef();
		CExpression *prefix = GPOS_NEW(mp) CExpression(mp, expression->Pop(), children);
		const BOOL matched = FMatchExpressionBinding(mp, rule, def->PsymOperand(0),
			prefix, model, depth + 1) && FMatchExpressionBinding(mp, rule,
			def->PsymOperand(1), (*expression)[expression->Arity() - 1], model, depth + 1);
		prefix->Release();
		return matched;
	}
	if (def->Arity() != expression->Arity() ||
		!(EdslexprNotTrue == def->Edslexpr()
			? COperator::EopScalarBooleanTest == expression->Pop()->Eopid() &&
				CScalarBooleanTest::EbtIsNotTrue ==
					CScalarBooleanTest::PopConvert(expression->Pop())->Ebt()
			: CUtils::FScalarBoolOp(expression, EdslexprAnd == def->Edslexpr()
			? CScalarBoolOp::EboolopAnd : EdslexprOr == def->Edslexpr()
			? CScalarBoolOp::EboolopOr : CScalarBoolOp::EboolopNot)))
	{
		return false;
	}
	for (ULONG i = 0; i < def->Arity(); i++)
	{
		if (!FMatchExpressionBinding(mp, rule, def->PsymOperand(i),
				(*expression)[i], model, depth + 1))
			return false;
	}
	return true;
}

}  // namespace

BOOL
CDSLMatcher::FMayMatchPredicate(const CDSLRule *rule, const CDSLOp *root, CExpression *expr)
{
	const auto *predicate = rule->Pexprdefs()->Pdef((*root->Pdrgpsym())[0]);
	return !predicate || predicate->Binding() != CDSLExpressionDefinitions::EMatch ||
		FScalarHeadMatches(predicate->Edslexpr(), expr);
}

BOOL
CDSLMatcher::FMatchPredicate(const CDSLSymbol *symbol, CExpression *expression,
							CDSLModel *model) const
{
	return FMatchExpression(symbol, expression, model);
}

BOOL
CDSLMatcher::FMatchExpression(const CDSLSymbol *symbol, CExpression *expression,
							 CDSLModel *model) const
{
	if (nullptr != m_prule && m_prule->FUsesTypedBindings())
	{
		return FMatchExpressionBinding(m_mp, m_prule, symbol, expression, model);
	}
	if (EdslsymFunc == symbol->Esymkind())
	{
		CExpressionArray *functions = CDSLExprListUtils::PdrgpexprFunctions(m_mp, expression);
		const BOOL matched = nullptr != functions && model->FBind(symbol, functions);
		CRefCount::SafeRelease(functions);
		return matched;
	}
	return model->FBind(symbol, expression);
}
