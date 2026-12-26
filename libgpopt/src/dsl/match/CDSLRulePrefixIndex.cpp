//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRulePrefixIndex.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRulePrefixIndex.h"

#include <algorithm>
#include <optional>

#include "CDSLAggMatcher.h"
#include "CDSLConjuncts.h"
#include "CDSLExistsMatcher.h"
#include "CDSLJoinMatcher.h"
#include "CDSLProjMatcher.h"
#include "CDSLFilterCarrier.h"
#include "../ir/CDSLAggSymbols.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLPolicy.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalSequenceProject.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/optimizer/COptimizerConfig.h"
#include "gpos/common/CAutoRef.h"

using namespace gpopt;

CDSLRulePrefixIndex::SExactEdge::~SExactEdge()
{
	GPOS_DELETE(m_pnodeChild);
}

CDSLRulePrefixIndex::SNode::SNode(CMemoryPool *mp)
	: m_pdrgpedgeExact(GPOS_NEW(mp) SExactEdgeArray(mp)),
	  m_pnodeInput(nullptr),
	  m_pdrgpentry(GPOS_NEW(mp) SRuleEntryArray(mp))
{
}

CDSLRulePrefixIndex::SNode::~SNode()
{
	m_pdrgpedgeExact->Release();
	GPOS_DELETE(m_pnodeInput);
	m_pdrgpentry->Release();
}

CDSLRulePrefixIndex::CDSLRulePrefixIndex(CMemoryPool *mp)
	: m_mp(mp),
	  m_pnodeRoot(nullptr),
	  m_ulNodes(0),
	  m_rules(GPOS_NEW(mp) CDSLRuleArray(mp)),
	  m_ulFallbackRules(0),
	  m_fFollowDSLSelectAlternatives(false)
{
	GPOS_ASSERT(nullptr != mp);
	m_pnodeRoot = PnodeNew();
}

CDSLRulePrefixIndex::~CDSLRulePrefixIndex()
{
	GPOS_DELETE(m_pnodeRoot);
	m_rules->Release();
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeNew()
{
	m_ulNodes++;
	return GPOS_NEW(m_mp) SNode(m_mp);
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeInput(SNode *pnode)
{
	GPOS_ASSERT(nullptr != pnode);
	if (nullptr == pnode->m_pnodeInput)
	{
		pnode->m_pnodeInput = PnodeNew();
	}
	return pnode->m_pnodeInput;
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeExact(SNode *pnode,
								 COperator::EOperatorId eopid,
								 ULONG ulChildren,
								 ULONG ulAdapterFlags)
{
	GPOS_ASSERT(nullptr != pnode);
	for (ULONG ul = 0; ul < pnode->m_pdrgpedgeExact->Size(); ul++)
	{
		SExactEdge *pedge = (*pnode->m_pdrgpedgeExact)[ul];
		if (eopid == pedge->m_eopid && ulChildren == pedge->m_ulChildren &&
			ulAdapterFlags == pedge->m_ulAdapterFlags)
		{
			return pedge->m_pnodeChild;
		}
	}

	SNode *pnodeChild = PnodeNew();
	pnode->m_pdrgpedgeExact->Append(
		GPOS_NEW(m_mp)
			SExactEdge(eopid, ulChildren, ulAdapterFlags, pnodeChild));
	return pnodeChild;
}

BOOL
CDSLRulePrefixIndex::FStructurallyExact(const CDSLOp *pop)
{
	GPOS_ASSERT(nullptr != pop);
	switch (pop->Edslop())
	{
		case EdslopInput:
		case EdslopInnerJoin:
		case EdslopLeftJoin:
		case EdslopFullJoin:
		case EdslopUnion:
		case EdslopIntersect:
		case EdslopExcept:
		case EdslopProjectSet:
		case EdslopCompute:
		case EdslopEmpty:
		case EdslopSemiJoin:
		case EdslopSemiApply:
		case EdslopAntiJoin:
		case EdslopAntiApply:
		case EdslopAntiJoinNotIn:
		case EdslopAntiApplyNotIn:
		case EdslopInnerApply:
		case EdslopLeftOuterApply:
		case EdslopWindowRows:
		case EdslopWindowFrame:
		case EdslopRowNumber:
		case EdslopMaxOneRow:
		case EdslopAssertMaxOneRow:
		case EdslopCTEConsumer:
		case EdslopCTEAnchor:
			return true;

		// These matchers expose one or more virtual/normalized views whose live
		// tree is not necessarily the literal DSL tree. Ending the prefix here is
		// the general adapter boundary; the full matcher still sees the rule.
		case EdslopFilter:
		case EdslopInSubFilter:
		case EdslopExists:
		case EdslopNotExists:
		case EdslopAny:
		case EdslopAll:
		case EdslopProj:
		case EdslopAgg:
		case EdslopSort:
		case EdslopLimit:
		case EdslopBind:
		case EdslopSentinel:
			return false;
	}
	return false;
}

BOOL
CDSLRulePrefixIndex::FInspectUnionTail(COperator::EOperatorId op, ULONG arity,
									   ULONG child, const SNode *state)
{
	return 1 == child && 2 < arity && 0 < state->m_pdrgpedgeExact->Size() &&
		(COperator::EopLogicalUnion == op || COperator::EopLogicalUnionAll == op);
}

BOOL
CDSLRulePrefixIndex::FEdgeMatchesOperator(const SExactEdge *pedge,
									  COperator *pop,
									  BOOL fGbAggHasSubquery)
{
	const BOOL fDedupAggView =
		COperator::EopLogicalGbAgg == pedge->m_eopid &&
		COperator::EopLogicalGbAggDeduplicate == pop->Eopid();
	if (pedge->m_eopid != pop->Eopid() && !fDedupAggView &&
		!CDSLJoinMatcher::FApplyAlias(pedge->m_eopid, pop->Eopid()))
		return false;
	if (COperator::EopLogicalSequenceProject == pop->Eopid() && !pop->FPattern())
		return CLogicalSequenceProject::PopConvert(pop)->FHasFrameSpecs() ==
			(0 != (pedge->m_ulAdapterFlags & SExactEdge::EafWindowFrame));
	if (0 != (pedge->m_ulAdapterFlags &
			  SExactEdge::EafGbAggHasSubquery) &&
		!fGbAggHasSubquery)
	{
		return false;
	}
	if (0 == (pedge->m_ulAdapterFlags &
			  (SExactEdge::EafGbAggGlobal |
			   SExactEdge::EafGbAggHasSubquery)))
	{
		return true;
	}

	CLogicalGbAgg *popGbAgg = CLogicalGbAgg::PopConvert(pop);
	return (0 == (pedge->m_ulAdapterFlags &
				  SExactEdge::EafGbAggGlobal) ||
			COperator::EgbaggtypeGlobal == popGbAgg->Egbaggtype());
}

CDSLRulePrefixIndex::SNode *
CDSLRulePrefixIndex::PnodeInsertOp(SNode *pnode, const CDSLOp *pop,
								   BOOL fSourceRoot, BOOL *pfComplete,
								   ULONG ulAdapterFlags, BOOL fLiteral, BOOL fFilterViews,
								   SNode **directAggregate, BOOL followAggregates)
{
	GPOS_ASSERT(nullptr != pnode);
	GPOS_ASSERT(nullptr != pop);
	GPOS_ASSERT(nullptr != pfComplete);

	// The exact matcher still exposes a fused ORCA order/limit as two DSL
	// nodes. Compile that representation once, including below other roots.
	if (fLiteral && EdslopLimit == pop->Edslop() &&
		1 == pop->UlChildren() && EdslopSort == (*pop)[0]->Edslop() &&
		1 == (*pop)[0]->UlChildren())
	{
		SNode *limit = PnodeExact(pnode, COperator::EopLogicalLimit, 1);
		return PnodeInsertOp(limit, (*(*pop)[0])[0], false, pfComplete,
			0, true /*literal*/, fFilterViews, directAggregate, followAggregates);
	}

	// Root-level adapters still have a stable physical prefix in their direct
	// shell. Compile that prefix, then continue into the relation view which the
	// corresponding matcher exposes. Routed shells were already rejected by the
	// bucket/root identity check in Insert().
	if (fSourceRoot && EdslopFilter == pop->Edslop())
	{
		const CDSLOp *popBase = pop;
		while (EdslopFilter == popBase->Edslop() &&
			   1 == popBase->UlChildren())
		{
			popBase = (*popBase)[0];
		}
		if (EdslopLeftOuterApply == popBase->Edslop())
		{
			// A value subquery below a general boolean expression is still encoded
			// in the live Select predicate before Select2Apply.  Its production
			// view is Filter(Apply), so the Apply is not a physical child that the
			// prefix can inspect yet.  Index the stable Select shell only and leave
			// the complete Filter/Apply validation to the Filter matcher.  This is
			// the Filter counterpart of the Project(Apply) adapter below.
			*pfComplete = false;
			return PnodeExact(
				pnode, COperator::EopLogicalSelect, 0 /*relational children*/);
		}
		SNode *pnodeCurrent = PnodeExact(
			pnode, COperator::EopLogicalSelect, 1 /*relational child*/);
		return PnodeInsertOp(pnodeCurrent, popBase, false, pfComplete);
	}

	if (fSourceRoot && EdslopProj == pop->Edslop() &&
		1 == pop->UlChildren())
	{
		const EDslOpKind edslopChild = (*pop)[0]->Edslop();
		const CDSLOp *popAfterProjectChain = (*pop)[0];
		while (EdslopProj == popAfterProjectChain->Edslop() &&
			   1 == popAfterProjectChain->UlChildren())
		{
			popAfterProjectChain = (*popAfterProjectChain)[0];
		}
		if (!pop->FDistinct() &&
			(EdslopInnerApply == popAfterProjectChain->Edslop() ||
			 EdslopLeftOuterApply == popAfterProjectChain->Edslop()))
		{
			// A pre-unnest Project has the Apply and any compensation Project
			// encoded in its scalar project list, not in its live relational child.
			// Index only the stable Project root for this Apply-terminated Project
			// chain; the shared match view remains the complete semantic gate. Using
			// zero relational children also gives memo binding construction a valid
			// witness instead of consuming the not-yet-materialized chain.
			*pfComplete = false;
			return PnodeExact(pnode, pop->Eopid(), 0);
		}

		ULONG ulAdapterFlags = SExactEdge::EafNone;
		if (pop->FDistinct())
		{
			// Only the terminal knows whether the target drops DISTINCT.
			ulAdapterFlags |= SExactEdge::EafGbAggGlobal;
		}
		else
		{
			if (EdslopLimit != edslopChild && EdslopSort != edslopChild)
			{
				ulAdapterFlags |= SExactEdge::EafProjectPeelLimit;
			}
			if (EdslopInput != edslopChild && EdslopProj != edslopChild &&
				EdslopAgg != edslopChild)
			{
				ulAdapterFlags |= SExactEdge::EafProjectPeelAgg;
			}
		}
		SNode *pnodeCurrent =
			PnodeExact(pnode, pop->Eopid(), 1, ulAdapterFlags);
		return PnodeInsertOp(pnodeCurrent, (*pop)[0], false, pfComplete);
	}

	if (fSourceRoot && EdslopAgg == pop->Edslop() &&
		1 == pop->UlChildren())
	{
		if (CDSLAggMatcher::FCompensationChainEndsInLeftApply((*pop)[0]))
		{
			// Before GbAgg2Apply, a subquery in an aggregate argument is encoded
			// in the scalar project list, not in the live relational child.  Index
			// the stable aggregate shell and let CDSLAggMatcher validate the exact
			// Apply, Project and aggregate compensation chain named by the rule.
			*pfComplete = false;
			return PnodeExact(pnode, COperator::EopLogicalGbAgg,
							  0 /*relational children*/,
							  SExactEdge::EafGbAggGlobal |
								  SExactEdge::EafGbAggHasSubquery);
		}
		// A real aggregate remains the same DSL operator when ORCA annotates a
		// Global GbAgg with a minimal grouping set before memo insertion.  Unlike
		// Proj* (the empty aggregate-list/dedup view), matching Agg does not delete
		// the grouping operator, so the annotation is not a semantic eligibility
		// gate.  The target builder conservatively recreates the full grouping set
		// and lets ORCA derive any valid minimal set for the rewritten child.
		SNode *pnodeCurrent =
			PnodeExact(pnode, COperator::EopLogicalGbAgg, 1,
					   SExactEdge::EafGbAggGlobal);
		return PnodeInsertOp(pnodeCurrent, (*pop)[0], false, pfComplete);
	}

	// At any depth, existential/quantified relations can be scalar subqueries
	// or tagged native Apply carriers. Their matchers own this boundary;
	// one literal operator would lose valid bindings (including correlated ones).
	const BOOL subqueryView = EdslopAny == pop->Edslop() || EdslopAll == pop->Edslop() ||
		(EdslopInSubFilter == pop->Edslop() && 1 == pop->Pdrgpsym()->Size()) ||
		((EdslopExists == pop->Edslop() || EdslopNotExists == pop->Edslop()) &&
		 0 == pop->Pdrgpsym()->Size());
	// Agg retains its optional Select-over-GbAgg HAVING representation even
	// with explicit bindings. It is not a literal one-node physical prefix.
	// Keep the adapter prefix and also bind the input of a direct Global GbAgg
	// when the template inspects it. Its matching alternative may be in the memo.
	// The direct aggregate path can inspect nested memo alternatives. The
	// adapter prefix is registered separately for Select-over-GbAgg (HAVING).
	if (followAggregates && EdslopAgg == pop->Edslop() && 1 == pop->UlChildren())
	{
		SNode *group = PnodeExact(pnode, COperator::EopLogicalGbAgg, 1,
								 SExactEdge::EafGbAggGlobal);
		return PnodeInsertOp(group, (*pop)[0], false, pfComplete, 0,
							 fLiteral, fFilterViews, nullptr, true);
	}
	if (nullptr != directAggregate && EdslopAgg == pop->Edslop() &&
		1 == pop->UlChildren() && EdslopInput != (*pop)[0]->Edslop())
	{
		*directAggregate = PnodeExact(pnode, COperator::EopLogicalGbAgg, 1,
									  SExactEdge::EafGbAggGlobal);
	}
	if (subqueryView || EdslopAgg == pop->Edslop() ||
		(fFilterViews && EdslopFilter == pop->Edslop()) ||
		(!fLiteral && !FStructurallyExact(pop)))
	{
		*pfComplete = false;
		return pnode;
	}

	if (EdslopInput == pop->Edslop())
	{
		*pfComplete = true;
		return PnodeInput(pnode);
	}

	// Explicit keyed membership and predicate existence are decorrelated
	// SemiJoins, unlike the scalar/tagged-Apply existential forms.
	const COperator::EOperatorId eopid =
		((EdslopInSubFilter == pop->Edslop() && 5 == pop->Pdrgpsym()->Size()) ||
		 (EdslopExists == pop->Edslop() && 3 == pop->Pdrgpsym()->Size()))
			? COperator::EopLogicalLeftSemiJoin : pop->Eopid();
	if (COperator::EopSentinel == eopid)
	{
		*pfComplete = false;
		return pnode;
	}

	if (fLiteral && EdslopProj == pop->Edslop() && pop->FDistinct())
	{
		ulAdapterFlags |= SExactEdge::EafGbAggGlobal;
		if (3 == pop->Pdrgpsym()->Size() && EdslopInput != (*pop)[0]->Edslop())
			ulAdapterFlags |= SExactEdge::EafGbAggPeelProject;
	}
	if (EdslopWindowFrame == pop->Edslop())
		ulAdapterFlags |= SExactEdge::EafWindowFrame;
	SNode *pnodeCurrent =
		PnodeExact(pnode, eopid, pop->UlChildren(), ulAdapterFlags);
	for (ULONG ul = 0; ul < pop->UlChildren(); ul++)
	{
		BOOL fChildComplete = false;
		pnodeCurrent =
			PnodeInsertOp(pnodeCurrent, (*pop)[ul], false, &fChildComplete,
						 0, fLiteral, fFilterViews, directAggregate, followAggregates);
		if (!fChildComplete)
		{
			*pfComplete = false;
			return pnodeCurrent;
		}
	}

	*pfComplete = true;
	return pnodeCurrent;
}

// The last scalar child carries the complete predicate or project list in
// these buckets. In particular, a Select over GbAgg carries HAVING, not the
// aggregate list, so a routed aggregate cannot use that predicate as evidence.
static ULONG
RequiredSubqueries(const CDSLRule *rule, COperator::EOperatorId bucket)
{
	const auto *root = rule->PfragSrc()->PopRoot();
	if (bucket == COperator::EopLogicalSelect &&
		(EdslopInnerApply == root->Edslop() ||
		 CDSLOpKindTable::FHasPreUnnestRepresentation(root->Edslop())))
		return CDSLExpressionDefinitions::EsqUnspecified;
	const auto *symbols = root->Pdrgpsym();
	if (!rule->FUsesTypedBindings() || !symbols || !symbols->Size()) return 0;
	const auto *defs = rule->Pexprdefs();
	const auto kind = root->Edslop();
	if (kind == EdslopFilter && bucket == COperator::EopLogicalInnerJoin)
		return defs->RequiredSubquery((*symbols)[0]) ? CDSLExpressionDefinitions::EsqUnspecified : 0;
	if (root->Eopid() != bucket) return 0;
	switch (kind)
	{
		case EdslopInnerJoin:
			if (symbols->Size() != 3) return 0;
			[[fallthrough]];
		case EdslopFilter:
		case EdslopCompute:
			return defs->RequiredSubquery((*symbols)[0]);
		case EdslopAgg:
		{
			dslir::SAggSymbols agg;
			if (!dslir::SAggSymbols::FRead(root, &agg)) return 0;
			return defs->RequiredSubquery(agg.functions);
		}
		case EdslopWindowRows:
		case EdslopWindowFrame:
			return defs->RequiredSubquery((*symbols)[symbols->Size() - 1]);
		default:
			return 0;
	}
}

// Context visits scalar children only. NOT EXISTS also represents Not(Exists(q)).
static ULONG
ScalarSubqueries(const CExpression *expr)
{
	GPOS_CHECK_STACK_SIZE;
	using Def = CDSLExpressionDefinitions;
	const auto *op = expr->Pop();
	if (!op->FScalar()) return 0;
	ULONG mask = 0;
	switch (op->Eopid())
	{
		case COperator::EopScalarSubquery: return Def::EsqScalar;
		case COperator::EopScalarSubqueryNotExists:
		case COperator::EopScalarSubqueryExists: return Def::EsqExists;
		case COperator::EopScalarSubqueryAny: mask = Def::EsqAny; break;
		case COperator::EopScalarSubqueryAll: mask = Def::EsqAll; break;
		default: break;
	}
	for (ULONG i = 0; i < expr->Arity(); ++i)
		mask |= ScalarSubqueries((*expr)[i]);
	return mask;
}

static BOOL
FHasGuard(const CDSLRule *rule, EDslConstraintKind kind, const CDSLSymbol *symbol)
{
	const auto *constraints = rule->Pdrgpcon();
	for (ULONG i = 0; i < constraints->Size(); ++i)
	{
		const auto *con = (*constraints)[i];
		if (con->Edslcon() == kind && (*con->Pdrgpsym())[0] == symbol)
			return true;
	}
	return false;
}

// Positional inputs can forward access paths by group. A repeated
// capture, table guard or computed project can observe the actual witness.
static BOOL
FForwardedPorts(const CDSLRule *rule)
{
	if (!rule->FUsesTypedBindings()) return false;
	auto strip = [](const CDSLOp *op) {
		return op->Edslop() == EdslopProj && op->FDistinct() &&
			op->Pdrgpsym()->Size() == 2 ? (*op)[0] : op;
	};
	const auto *src = rule->PfragSrc()->PopRoot();
	const auto *dst = rule->PfragTgt()->PopRoot();
	const BOOL apply = CDSLOpKindTable::FApply(src->Edslop());
	if (apply)
	{
		// Only the outer input is opaque. Apply can inspect the inner plan
		// for correlation, demand safety and cardinality.
		if (!CDSLOpKindTable::FJoin(dst->Edslop()) ||
			src->Pdrgpsym()->Size() != 4 || dst->Pdrgpsym()->Size() != 3)
			return false;
	}
	else
	{
		src = strip(src);
		dst = strip(dst);
		if (src->Edslop() != EdslopUnion || dst->Edslop() != EdslopUnion ||
			src->Pdrgpsym()->Size() != 4 || dst->Pdrgpsym()->Size() != 4)
			return false;
		// Narrowing a DISTINCT set requires checking demand on the actual children.
		if (src->FDistinct() && rule->PsymBindingOrigin((*dst->Pdrgpsym())[0]) != (*src->Pdrgpsym())[0])
			return false;
	}
	for (ULONG i = 0; i < 2; ++i)
	{
		const auto *input = (*src)[i];
		const auto *output = apply ? (*dst)[i] : strip((*dst)[i]);
		if (input->Edslop() != EdslopInput || output->Edslop() != EdslopInput ||
			rule->PsymBindingOrigin((*output->Pdrgpsym())[0]) != (*input->Pdrgpsym())[0])
			return false;
	}
	const auto *outer = (*(*src)[0]->Pdrgpsym())[0];
	if (outer == (*(*src)[1]->Pdrgpsym())[0]) return false;
	for (ULONG i = 0; i < rule->Pdrgpcon()->Size(); ++i)
	{
		const auto *c = (*rule->Pdrgpcon())[i];
		const auto kind = c->Edslcon();
		if (apply && (kind == EdslconAttrsSub || kind == EdslconOutputAttrs)) continue;
		if (!apply && kind != EdslconAttrsSub && kind != EdslconErrorFree) return false;
		for (ULONG j = 0; j < c->Pdrgpsym()->Size(); ++j)
		{
			const auto *arg = (*c->Pdrgpsym())[j];
			if (arg->Esymkind() == EdslsymTable && (!apply || rule->PsymBindingOrigin(arg) == outer))
				return false;
		}
	}
	const auto *defs = rule->Pexprdefs();
	for (ULONG i = 0; i < defs->UlDefinitions(); ++i)
	{
		const auto *def = defs->PdefAt(i);
		if (def->Binding() != CDSLExpressionDefinitions::EBuild ||
			(def->Edslexpr() != EdslexprRef && (apply || def->Edslexpr() != EdslexprNullSafeEq)))
			return false;
	}
	return true;
}

BOOL
CDSLRulePrefixIndex::SNode::FPortTerminals() const
{
	for (ULONG i = 0; i < m_pdrgpentry->Size(); ++i)
	{
		const auto *entry = (*m_pdrgpentry)[i];
		if (entry->m_portsOnly) continue;
		const auto *ctxt = COptCtxt::PoctxtFromTLS();
		if (!ctxt || !CDSLRuleEngine::Instance()) return false;
		const auto *policy = ctxt->PdslPolicySnapshot()->Ppolicy(entry->m_prule);
		if (!policy || (policy->m_fEnabled && policy->m_edslplacement == EdslplacementCBO))
			return false;
	}
	return true;
}

CDSLRulePrefixIndex::SRuleEntry::SRuleEntry(CDSLRule *rule, ULONG ordinal, ULONG subqueryMask)
	: m_prule(rule), m_ulOrdinal(ordinal), m_subqueryMask(subqueryMask), m_emptyOn{},
	  m_portsOnly(FForwardedPorts(rule))
{
	const auto *root = rule->PfragSrc()->PopRoot();
	const auto *symbols = root->Pdrgpsym();
	if (rule->FUsesTypedBindings() && CDSLOpKindTable::FJoin(root->Edslop()) &&
		symbols && 3 == symbols->Size())
		for (ULONG side = 0; side < 2; ++side)
			m_emptyOn[side] = FHasGuard(rule, EdslconAttrsEmpty, (*symbols)[side + 1]);
	dslir::SAggSymbols agg;
	if (rule->FUsesTypedBindings() && dslir::SAggSymbols::FRead(root, &agg))
		m_requiresGroupKeys = FHasGuard(rule, EdslconAttrsNonEmpty, agg.group) ||
			FHasGuard(rule, EdslconMinimalGrouping, agg.group);
}

static BOOL
FRequiresUncorrelatedApply(const CDSLRule *rule, COperator::EOperatorId bucket)
{
	const auto *root = rule->PfragSrc()->PopRoot();
	const auto *symbols = root->Pdrgpsym();
	// IN can lift a correlated comparison from the inner Select into ON.
	if (!rule->FUsesTypedBindings() || !CDSLOpKindTable::FApply(root->Edslop()) ||
		!symbols || symbols->Size() != 4 || bucket == COperator::EopLogicalSelect ||
		bucket == COperator::EopLogicalLeftSemiApplyIn)
		return false;
	return FHasGuard(rule, EdslconAttrsEmpty, (*symbols)[3]);
}

void
CDSLRulePrefixIndex::Insert(CDSLRule *prule, ULONG ulOrdinal,
							 COperator::EOperatorId eopidBucket)
{
	GPOS_ASSERT(nullptr != prule);
	prule->AddRef();
	m_rules->Append(prule);

	const CDSLOp *popRoot = prule->PfragSrc()->PopRoot();
	const ULONG subqueryMask = RequiredSubqueries(prule, eopidBucket);
	m_requiresSubquery &= subqueryMask != 0;
	m_requiresUncorrelatedApply &= FRequiresUncorrelatedApply(prule, eopidBucket);
	m_distinctOnly &= popRoot->FDistinct() &&
		(EdslopProj == popRoot->Edslop() || EdslopUnion == popRoot->Edslop());
	SNode *pnodeTerminal = m_pnodeRoot;
	BOOL fComplete = false;

	// A rule routed to a different shell is handled through a representation
	// adapter. Its literal source root is not a necessary prefix in this bucket.
	const BOOL fDedupAggView =
		EdslopProj == popRoot->Edslop() && popRoot->FDistinct() &&
		COperator::EopLogicalGbAggDeduplicate == eopidBucket;
	const BOOL fCorrelatedNotInApplyView =
		EdslopAntiApplyNotIn == popRoot->Edslop() &&
		COperator::EopLogicalLeftAntiSemiCorrelatedApplyNotIn == eopidBucket;
	const BOOL fSemiApplyView =
		EdslopSemiApply == popRoot->Edslop() &&
		2 == popRoot->UlChildren() &&
		EdslopFilter == (*popRoot)[1]->Edslop() &&
		(COperator::EopLogicalLeftSemiCorrelatedApply == eopidBucket ||
		 COperator::EopLogicalLeftSemiApplyIn == eopidBucket ||
		 COperator::EopLogicalLeftSemiCorrelatedApplyIn == eopidBucket);
	const BOOL fAntiApplyView =
		EdslopAntiApply == popRoot->Edslop() &&
		2 == popRoot->UlChildren() &&
		EdslopFilter == (*popRoot)[1]->Edslop() &&
		COperator::EopLogicalLeftAntiSemiCorrelatedApply == eopidBucket;
	m_fFollowDSLSelectAlternatives =
		m_fFollowDSLSelectAlternatives || fSemiApplyView || fAntiApplyView;
	const BOOL fCorrelatedApply =
		(EdslopInnerApply == popRoot->Edslop() &&
		 COperator::EopLogicalInnerCorrelatedApply == eopidBucket) ||
		(EdslopLeftOuterApply == popRoot->Edslop() &&
		 COperator::EopLogicalLeftOuterCorrelatedApply == eopidBucket) ||
		(EdslopSemiApply == popRoot->Edslop() &&
		 COperator::EopLogicalLeftSemiCorrelatedApply == eopidBucket) ||
		(EdslopAntiApply == popRoot->Edslop() &&
		 COperator::EopLogicalLeftAntiSemiCorrelatedApply == eopidBucket);
	if (EdslopUnion == popRoot->Edslop() && popRoot->FDistinct() &&
		COperator::EopLogicalGbAgg == eopidBucket)
	{
		// PexprDistinctUnion needs a direct UNION ALL child. Follow all its
		// memo alternatives and leave grouping keys and arm maps to the view.
		auto *group = PnodeExact(m_pnodeRoot, eopidBucket, 1, SExactEdge::EafGbAggGlobal);
		pnodeTerminal = PnodeExact(group, COperator::EopLogicalUnionAll, 0);
	}
	else if ((popRoot->Eopid() == eopidBucket || fCorrelatedApply) &&
		prule->FUsesTypedBindings())
	{
		// Retain literal relational levels, including Filters below both Join
		// branches, but honor operators with multiple native representations.
		// Pure references stop at Filter view boundaries without changing the
		// exact adapters of other operators (e.g. Proj* and fused Limit/Sort).
		// In its direct Select bucket, even a target-only binding matches the
		// actual root Filter. Nested Filters may still use representation views.
		const CDSLOp *prefix = popRoot;
		if (EdslopFilter == popRoot->Edslop() &&
			!prule->Pexprdefs()->FHasMatchBindings())
		{
			pnodeTerminal = PnodeExact(pnodeTerminal, COperator::EopLogicalSelect, 1);
			prefix = (*popRoot)[0];
		}
		SNode *directAggregate = nullptr;
		SNode *start = pnodeTerminal;
		pnodeTerminal = PnodeInsertOp(start, prefix, false,
			&fComplete, 0, true /*literal*/,
			!prule->Pexprdefs()->FHasMatchBindings(), &directAggregate);
		if (nullptr != directAggregate)
		{
			directAggregate->m_pdrgpentry->Append(
				GPOS_NEW(m_mp) SRuleEntry(prule, ulOrdinal, subqueryMask));
			SNode *inspected = PnodeInsertOp(start, prefix, false, &fComplete, 0,
				true, !prule->Pexprdefs()->FHasMatchBindings(), nullptr, true);
			if (inspected != directAggregate && inspected != pnodeTerminal)
				inspected->m_pdrgpentry->Append(GPOS_NEW(m_mp) SRuleEntry(prule, ulOrdinal, subqueryMask));
		}
	}
	else if (popRoot->Eopid() == eopidBucket || fDedupAggView ||
			 fCorrelatedNotInApplyView || fSemiApplyView || fAntiApplyView)
	{
		pnodeTerminal = PnodeInsertOp(m_pnodeRoot, popRoot, true, &fComplete);
	}

	if (m_pnodeRoot == pnodeTerminal)
	{
		m_ulFallbackRules++;
	}
	auto *entry = GPOS_NEW(m_mp) SRuleEntry(prule, ulOrdinal, subqueryMask);
	pnodeTerminal->m_pdrgpentry->Append(entry);
	for (ULONG side = 0; side < 2; ++side)
		m_allRequireEmptyOn[side] &= popRoot->Eopid() == eopidBucket && entry->m_emptyOn[side];
}

BOOL
CDSLRulePrefixIndex::FRuleAvailable(const SRuleEntry *pentry)
{
	GPOS_ASSERT(nullptr != pentry);
	COptCtxt *poctxt = COptCtxt::PoctxtFromTLS();
	if (nullptr == poctxt)
	{
		return true;
	}

	const ULONG ulRuleId = pentry->m_prule->UlRuleId(pentry->m_ulOrdinal);
	if (!poctxt->FDSLAlternativeBudgetExhausted(ulRuleId))
	{
		return true;
	}

	poctxt->RecordDSLRuleBudgetSkip(ulRuleId);
	return false;
}

BOOL
CDSLRulePrefixIndex::FNodeHasAvailableTerminal(const SNode *pnode)
{
	for (ULONG ul = 0; ul < pnode->m_pdrgpentry->Size(); ul++)
	{
		if (FRuleAvailable((*pnode->m_pdrgpentry)[ul]))
		{
			return true;
		}
	}
	return false;
}

BOOL
CDSLRulePrefixIndex::FNodeHasAvailableRule(const SNode *pnode)
{
	if (FNodeHasAvailableTerminal(pnode))
	{
		return true;
	}
	if (!pnode->m_pnodeInput && !pnode->m_pdrgpedgeExact->Size()) return false;
	// Every inserted edge leads to a terminal. Only a budget can make it unavailable.
	auto *context = COptCtxt::PoctxtFromTLS();
	if (!context) return true;
	const auto *hint = context->GetOptimizerConfig()->GetHint();
	if (!hint->UlDSLRuleMaxAlternatives() && !hint->UlDSLRuleMaxAlternativesPerRule())
		return true;

	if (nullptr != pnode->m_pnodeInput &&
		FNodeHasAvailableRule(pnode->m_pnodeInput))
	{
		return true;
	}
	for (ULONG ul = 0; ul < pnode->m_pdrgpedgeExact->Size(); ul++)
	{
		if (FNodeHasAvailableRule(
				(*pnode->m_pdrgpedgeExact)[ul]->m_pnodeChild))
		{
			return true;
		}
	}
	return false;
}

void
CDSLRulePrefixIndex::AppendAvailableEntries(const SNode *node, MatchedRules &entries)
{
	for (ULONG i = 0; i < node->m_pdrgpentry->Size(); ++i)
	{
		const auto *entry = (*node->m_pdrgpentry)[i];
		if (FRuleAvailable(entry))
			entries.push_back(entry);
	}
}

CDSLRulePrefixIndex::SExactEdge::EAdapterFlags
CDSLRulePrefixIndex::SExactEdge::Wrapper(COperator::EOperatorId op, ULONG arity) const
{
	if ((m_ulAdapterFlags & EafProjectPeelLimit) &&
		COperator::EopLogicalLimit == op && 3 == arity)
		return EafProjectPeelLimit;
	if ((m_ulAdapterFlags & EafProjectPeelAgg) &&
		COperator::EopLogicalGbAgg == op && 2 == arity)
		return EafProjectPeelAgg;
	if ((m_ulAdapterFlags & EafGbAggPeelProject) &&
		COperator::EopLogicalProject == op && 2 == arity)
		return EafGbAggPeelProject;
	return EafNone;
}

void
CDSLRulePrefixIndex::MatchFirstChild(CMemoryPool *mp, const SExactEdge *edge,
									CExpression *child, MatchedRules &entries,
									NextNodes *next) const
{
	const auto *state = edge->m_pnodeChild;
	MatchOne(mp, state, child, entries, next);
	if (!edge->HasWrapper()) return;

	// Only ORDER/LIMIT can expose more than one level of wrappers.
	const auto wrapper = edge->Wrapper(child->Pop()->Eopid(), child->Arity());
	if (SExactEdge::EafNone == wrapper) return;
	do
	{
		child = (*child)[0];
		MatchOne(mp, state, child, entries, next);
	} while (SExactEdge::EafProjectPeelLimit == wrapper &&
			 wrapper == edge->Wrapper(child->Pop()->Eopid(), child->Arity()));
}

void
CDSLRulePrefixIndex::MatchOne(CMemoryPool *mp, const SNode *node,
							  CExpression *expr, MatchedRules &entries,
							  NextNodes *next) const
{
	GPOS_ASSERT(nullptr != mp && nullptr != node && nullptr != expr);

	// Input consumes the complete subtree and resumes at its next sibling.
	const auto *input = node->m_pnodeInput;
	if (input && FNodeHasAvailableRule(input))
	{
		AppendAvailableEntries(input, entries);
		if (next) next->push_back(input);
	}
	if (0 == node->m_pdrgpedgeExact->Size()) return;

	const BOOL hasSubquery = COperator::EopLogicalGbAgg == expr->Pop()->Eopid() &&
		2 == expr->Arity() && (*expr)[1]->DeriveHasSubquery();
	CAutoRef<CExpression> binarySet;
	for (ULONG i = 0; i < node->m_pdrgpedgeExact->Size(); ++i)
	{
		const auto *edge = (*node->m_pdrgpedgeExact)[i];
		const ULONG count = edge->m_ulChildren;
		if (!FEdgeMatchesOperator(edge, expr->Pop(), hasSubquery) ||
			expr->Arity() < count || !FNodeHasAvailableRule(edge->m_pnodeChild))
			continue;

		AppendAvailableEntries(edge->m_pnodeChild, entries);
		if (0 == count)
		{
			if (next) next->push_back(edge->m_pnodeChild);
			continue;
		}

		// Pass the caller's destination straight through unary chains and
		// last children. Intermediate siblings alone need local storage.
		NextNodes current, pending;
		MatchFirstChild(mp, edge, (*expr)[0], entries,
						1 == count ? next : &current);
		for (ULONG pos = 1; pos < count && !current.empty(); ++pos)
		{
			NextNodes *out = pos + 1 == count ? next : &pending;
			for (const auto *state : current)
			{
				auto *child = (*expr)[pos];
				// A binary UNION template sees the remaining arms as one UNION ALL.
				if (FInspectUnionTail(edge->m_eopid, expr->Arity(), pos, state))
				{
					if (!binarySet.Value())
						binarySet = CDSLMatchView::PexprBinarySetOp(mp, expr);
					if (binarySet.Value()) child = (*binarySet.Value())[1];
				}
				MatchOne(mp, state, child, entries, out);
			}
			current.swap(pending);
			pending.clear();
		}
	}
}

// A local ON can only expose a pushed chain of two-slot Filters over a keyed join.
static BOOL
FMayMatchJoinFilter(const CDSLOp *filter, CExpression *join, BOOL complete,
					std::optional<BOOL> &localOn)
{
	if (!complete && dslfilter::PopCarrierBase(filter, join->Pop()->Eopid())) return true;
	if (!localOn)
		localOn = !(*join)[2]->DeriveHasSubquery() && CDSLMatchView::FLocalJoinPredicate(join);
	return !*localOn;
}

// Test only a direct relational input. Adapters which replace a child
// (e.g. lifting an IN predicate) must run their own matcher.
static BOOL
FMayMatchInput(const CDSLOp *pattern, CExpression *input, BOOL requiresGroupKeys = false)
{
	if (input->Pop()->FPattern()) return true;
	const auto op = input->Pop()->Eopid();
	switch (pattern->Edslop())
	{
		case EdslopUnion:
			// UNION DISTINCT also admits an aggregate over UNION ALL.
			return pattern->FDistinct() || pattern->Eopid() == op;
		case EdslopIntersect:
		case EdslopExcept:
		case EdslopCompute:
		case EdslopProjectSet:
		case EdslopInnerJoin:
		case EdslopLeftJoin:
		case EdslopFullJoin:
			return pattern->Eopid() == op;
		case EdslopInnerApply:
			// A legacy inner Apply can lower a Select before matching.
			if (op == COperator::EopLogicalSelect) return true;
			[[fallthrough]];
		case EdslopLeftOuterApply:
		case EdslopSemiApply:
		case EdslopAntiApply:
		case EdslopAntiApplyNotIn:
			return pattern->Eopid() == op || CDSLJoinMatcher::FApplyAlias(pattern->Eopid(), op);
		case EdslopFilter:
		{
			if (dslfilter::FSubqueryCarrier(op))
				return nullptr != dslfilter::PopCarrierBase(pattern, op);
			if (COperator::EopLogicalInnerJoin != op) return COperator::EopLogicalSelect == op;
			std::optional<BOOL> localOn;
			return input->Arity() != 3 || !(*input)[2]->Pop()->FScalar() ||
				!(*input)[0]->Pop()->FLogical() || !(*input)[1]->Pop()->FLogical() ||
				FMayMatchJoinFilter(pattern, input, false, localOn);
		}
		case EdslopAgg:
		{
			CDSLMatchView::SAggregate view;
			if (!CDSLMatchView::FAggregate(input, true, &view)) return false;
			auto *agg = view.m_pexprAgg;
			// An empty group vector cannot satisfy AttrsNonEmpty or MinimalGrouping.
			if (requiresGroupKeys && !agg->Pop()->FPattern())
			{
				const auto *keys = CLogicalGbAgg::PopConvert(agg->Pop())->Pdrgpcr();
				if (!keys || !keys->Size()) return false;
			}
			// Subquery lowering can supply a compensation chain absent from the live child.
			if (pattern->UlChildren() == 1 &&
				!CDSLAggMatcher::FCompensationChainEndsInLeftApply((*pattern)[0]) &&
				!FMayMatchInput((*pattern)[0], (*agg)[0]))
				return false;
			// Nonempty grouping without aggregate functions is Proj*. GROUP BY () can be Agg.
			if (agg->Pop()->FPattern() || (*agg)[1]->Pop()->Eopid() != COperator::EopScalarProjectList ||
				(*agg)[1]->Arity()) return true;
			const auto *keys = CLogicalGbAgg::PopConvert(agg->Pop())->Pdrgpcr();
			return !keys || keys->Size() == 0;
		}
		default:
			return true;
	}
}

// Check only the relation visible to the membership matcher. A pushed
// comparison or correlated EXISTS can synthesize a different inner input.
static BOOL
FMayMatchMembership(EDslOpKind kind, CExpression *expr)
{
	const auto op = expr->Pop()->Eopid();
	if (op == COperator::EopLogicalSelect && expr->Arity() == 2)
	{
		const auto quantifier = kind == EdslopAll ? COperator::EopScalarSubqueryAll
												: COperator::EopScalarSubqueryAny;
		return dslmatch::FAnyConjunct((*expr)[1], [&](CExpression *term) {
			if (kind == EdslopInSubFilter && CDSLMatchView::FDirectExists(term)) return true;
			return term->Pop()->Eopid() == quantifier && term->Arity() == 2 &&
				CDSLProjMatcher::FDistinctCarrier((*term)[0]->Pop()->Eopid());
		});
	}
	if (expr->Arity() != 3) return true;
	if (kind == EdslopInSubFilter && op != COperator::EopLogicalLeftSemiJoin &&
		(op != COperator::EopLogicalLeftSemiApplyIn || CUtils::FScalarConstTrue((*expr)[2])))
		return true;
	return CDSLProjMatcher::FDistinctCarrier((*expr)[1]->Pop()->Eopid());
}

BOOL
CDSLRulePrefixIndex::SRuleEntry::FMayMatchShape(CExpression *expr) const
{
	const auto *source = m_prule->PfragSrc()->PopRoot();
	if (source->Edslop() == EdslopAgg)
		return FMayMatchInput(source, expr, m_requiresGroupKeys);
	if (m_prule->FUsesTypedBindings() && source->UlChildren() == 2 && !expr->Pop()->FPattern())
	{
		const auto kind = source->Edslop();
		const auto op = expr->Pop()->Eopid();
		const auto *rhs = (*source)[1];
		const BOOL distinct = EdslopProj == rhs->Edslop() && rhs->FDistinct();
		if ((EdslopExists == kind || EdslopNotExists == kind) && !source->Pdrgpsym()->Size())
		{
			auto *inner = CDSLExistsMatcher::PexprInner(source, expr);
			return inner && FMayMatchInput((*source)[0], (*expr)[0]) &&
				(distinct ? CDSLProjMatcher::FDistinctCarrier(inner->Pop()->Eopid()) :
					FMayMatchInput(rhs, inner));
		}
		if (distinct && (kind == EdslopAny || kind == EdslopAll || kind == EdslopInSubFilter))
			return FMayMatchMembership(kind, expr);
		if (CDSLOpKindTable::FApply(kind) && expr->Arity() == 3 &&
			CDSLJoinMatcher::FApplyAlias(source->Eopid(), op) && op != COperator::EopLogicalLeftSemiApplyIn)
			return FMayMatchInput((*source)[0], (*expr)[0]) && FMayMatchInput(rhs, (*expr)[1]);
	}
	if (m_prule->FUsesTypedBindings() && source->Eopid() == expr->Pop()->Eopid())
	{
		if (source->Edslop() == EdslopCompute && expr->Arity() == 2 && source->UlChildren() == 1)
			return FMayMatchInput((*source)[0], (*expr)[0]);
		if (source->Edslop() == EdslopFilter && expr->Arity() == 2 && (*expr)[1]->Pop()->FScalar())
			return CDSLMatcher::FMayMatchPredicate(m_prule, source, (*expr)[1]) &&
				FMayMatchInput((*source)[0], (*expr)[0]);
		// FMatchOn keeps both inputs positional. Key-based inner joins can reverse them.
		if (expr->Arity() == 3 && source->UlChildren() == 2 &&
			(CDSLOpKindTable::FApply(source->Edslop()) ||
			 (CDSLOpKindTable::FJoin(source->Edslop()) && source->Pdrgpsym()->Size() == 3)) &&
			(!FMayMatchInput((*source)[0], (*expr)[0]) || !FMayMatchInput((*source)[1], (*expr)[1])))
			return false;
	}
	// A two-slot DISTINCT matches its relational input without absorbing a Project.
	if (EdslopProj == source->Edslop() && source->FDistinct() &&
		2 == source->Pdrgpsym()->Size() && 2 == expr->Arity())
	{
		source = (*source)[0];
		const BOOL grouping = expr->Pop()->Eopid() == COperator::EopLogicalGbAgg ||
			expr->Pop()->Eopid() == COperator::EopLogicalGbAggDeduplicate;
		// A compatible local stage and its identity carriers are transparent to Proj*.
		if (m_prule->FUsesTypedBindings() && grouping && !expr->Pop()->FPattern() &&
			!(*expr)[1]->Arity() && CLogicalGbAgg::PopConvert(expr->Pop())->FGlobal())
		{
			expr = CDSLMatchView::PexprDedupInput(expr);
			if (!FMayMatchInput(source, expr)) return false;
		}
		else
			expr = (*expr)[0];
		if (EdslopProj == source->Edslop() && source->FDistinct() && !expr->Pop()->FPattern())
		{
			// Keep identity carriers which may hide a local dedup stage.
			const auto op = expr->Pop()->Eopid();
			return COperator::EopLogicalGbAgg == op || COperator::EopLogicalGbAggDeduplicate == op ||
				COperator::EopLogicalSelect == op || COperator::EopLogicalProject == op ||
				COperator::EopLogicalLeftSemiJoin == op;
		}
	}
	if (3 != expr->Arity() || !(*expr)[2]->Pop()->FScalar() ||
		!CDSLOpKindTable::FJoin(source->Edslop()) || source->Eopid() != expr->Pop()->Eopid() ||
		3 != source->Pdrgpsym()->Size() || !m_prule->FUsesTypedBindings())
		return true;

	// FJoinDependencies intersects ON references with each input. Inverting a
	// NOT IN comparison preserves both operands, but changes the predicate.
	auto *on = (*expr)[2];
	for (ULONG side = 0; side < 2; ++side)
		if (m_emptyOn[side] && (*expr)[side]->Pop()->FLogical() &&
			!on->DeriveUsedColumns()->IsDisjoint((*expr)[side]->DeriveOutputColumns()))
			return false;
	return EdslopAntiJoinNotIn == source->Edslop() || CDSLMatcher::FMayMatchPredicate(m_prule, source, on);
}

CDSLRuleArray *
CDSLRulePrefixIndex::PdrgpruleCandidates(CMemoryPool *mp, CExpression *pexpr) const
{
	GPOS_ASSERT(nullptr != mp && nullptr != pexpr);

	MatchedRules entries;
	AppendAvailableEntries(m_pnodeRoot, entries);
	MatchOne(mp, m_pnodeRoot, pexpr, entries, nullptr);

	// Different adapter paths can reach the same rule. Restore file order
	// before emitting one owning reference for each candidate.
	std::sort(entries.begin(), entries.end(), [](const auto *left, const auto *right) {
		return left->m_ulOrdinal < right->m_ulOrdinal;
	});
	const ULONG capacity = std::min<size_t>(entries.size(), UlRules());
	auto *rules = GPOS_NEW(mp) CDSLRuleArray(mp, capacity);
	CDSLRule *previous = nullptr;
	CExpression *scalar = pexpr->Arity() ? (*pexpr)[pexpr->Arity() - 1] : nullptr;
	const auto op = pexpr->Pop()->Eopid();
	const BOOL join = COperator::EopLogicalInnerJoin == op && pexpr->Arity() == 3 &&
		scalar->Pop()->FScalar() && (*pexpr)[0]->Pop()->FLogical() && (*pexpr)[1]->Pop()->FLogical();
	std::optional<BOOL> localOn;
	std::optional<ULONG> subqueries;
	const BOOL minimal = (COperator::EopLogicalGbAgg == op ||
						  COperator::EopLogicalGbAggDeduplicate == op) &&
		!pexpr->Pop()->FPattern() && CLogicalGbAgg::PopConvert(pexpr->Pop())->PdrgpcrMinimal();
	for (const auto *entry : entries)
	{
		CDSLRule *rule = entry->m_prule;
		if (rule == previous) continue;
		previous = rule;
		const auto *source = rule->PfragSrc()->PopRoot();
		if (EdslopProj == source->Edslop() && source->FDistinct())
		{
			if (minimal && !rule->PfragTgt()->PopRoot()->FDistinct()) continue;
			// Mixed Agg/Proj* buckets cannot reject an ordinary aggregate until
			// dispatch. Only a DISTINCT aggregate exposes a virtual dedup.
			if (op == COperator::EopLogicalGbAgg && pexpr->Arity() == 2 &&
				scalar->Pop()->Eopid() == COperator::EopScalarProjectList &&
				scalar->Arity() && !scalar->DeriveTotalDistinctAggs())
				continue;
		}
		// The only GbAgg carrier of Union* is a dedup over UNION ALL.
		if (COperator::EopLogicalGbAgg == op && EdslopUnion == source->Edslop() &&
			(minimal || 2 != pexpr->Arity() || scalar->Arity() ||
			 COperator::EopLogicalUnionAll != (*pexpr)[0]->Pop()->Eopid()))
			continue;
		if (join && EdslopFilter == source->Edslop() && rule->FUsesTypedBindings())
		{
			// Only two-port filters without source patterns can recover a pushed-down predicate.
			const BOOL complete = rule->Pexprdefs()->FHasMatchBindings();
			if (complete && !CDSLMatcher::FMayMatchPredicate(rule, source, scalar)) continue;
			if (!FMayMatchJoinFilter(source, pexpr, complete, localOn)) continue;
		}
		if (entry->m_subqueryMask && scalar && scalar->Pop()->FScalar())
		{
			if (!scalar->DeriveHasSubquery()) continue;
			if (entry->m_subqueryMask != CDSLExpressionDefinitions::EsqUnspecified)
			{
				if (!subqueries) subqueries = ScalarSubqueries(scalar);
				if (!(entry->m_subqueryMask & *subqueries)) continue;
			}
		}
		if (!entry->FMayMatchShape(pexpr)) continue;
		rule->AddRef();
		rules->Append(rule);
	}
	return rules;
}

// EOF
