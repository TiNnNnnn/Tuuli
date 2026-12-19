// Keyed joins bind whole pairs of columns and preserve the original predicate.
#include "CDSLJoinMatcher.h"

#include <utility>
#include <vector>

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/CPropConstraint.h"
#include "gpopt/dsl/CDSLColumnDomain.h"
#include "gpopt/dsl/CDSLConstraintChecker.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"
#include "gpopt/dsl/CDSLMatchView.h"
#include "gpopt/dsl/CDSLMatcher.h"
#include "gpopt/operators/CPredicateUtils.h"

using namespace gpopt;

namespace
{
// Repeated source symbols constrain the join directly; legacy AttrsEq peers
// must agree with that binding and with each other.
const CColRefArray *
PdrgpcrExpectedJoinKeys(const CDSLRule *prule, const CDSLSymbol *psymJoin,
					const CDSLModel *pmodel)
{
	const CColRefArray *pdrgpcrExpected = pmodel->PdrgpcrAttrs(psymJoin);
	if (nullptr == prule || !prule->Pexprdefs()->FHasLegacyEqualities())
	{
		return pdrgpcrExpected;
	}

	CDSLConstraintArray *pdrgpcon = prule->Pdrgpcon();
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		if (EdslconAttrsEq != pcon->Edslcon() ||
			2 != pcon->Pdrgpsym()->Size())
		{
			continue;
		}
		const CDSLSymbol *psymFirst = (*pcon->Pdrgpsym())[0];
		const CDSLSymbol *psymSecond = (*pcon->Pdrgpsym())[1];
		const CDSLSymbol *psymPeer = nullptr;
		if (psymJoin == psymFirst)
		{
			psymPeer = psymSecond;
		}
		else if (psymJoin == psymSecond)
		{
			psymPeer = psymFirst;
		}
		if (nullptr == psymPeer || EdslsideSource != psymPeer->Eside())
		{
			continue;
		}

		CColRefArray *pdrgpcrPeer = pmodel->PdrgpcrAttrs(psymPeer);
		if (nullptr == pdrgpcrPeer)
		{
			continue;
		}
		if (nullptr == pdrgpcrExpected)
		{
			pdrgpcrExpected = pdrgpcrPeer;
			continue;
		}
		if (!pdrgpcrExpected->Equals(pdrgpcrPeer))
		{
			return nullptr;
		}
	}
	return pdrgpcrExpected;
}

// A prebound vector orders whole equality pairs. Check both sides together so
// a commuted join cannot combine the first column of one pair with another.
BOOL
FAlignJoinKeys(const CColRefArray *expectedLeft, const CColRefArray *expectedRight,
               CColRefArray *left, CColRefArray *right, BOOL reorder)
{
	const ULONG size = left->Size();
	GPOS_ASSERT(size == right->Size());
	if ((nullptr == expectedLeft || expectedLeft->Equals(left)) &&
		(nullptr == expectedRight || expectedRight->Equals(right)))
		return true;
	if ((nullptr != expectedLeft && expectedLeft->Size() != size) ||
		(nullptr != expectedRight && expectedRight->Size() != size))
		return false;

	std::vector<BOOL> used(size, false);
	std::vector<std::pair<CColRef *, CColRef *>> ordered;
	for (ULONG i = 0; i < size; ++i)
	{
		ULONG match = size;
		for (ULONG j = 0; j < size; ++j)
		{
			if (used[j] || (nullptr != expectedLeft && (*expectedLeft)[i] != (*left)[j]) ||
				(nullptr != expectedRight && (*expectedRight)[i] != (*right)[j]))
				continue;
			if (match != size) return false;
			match = j;
		}
		if (match == size) return false;
		used[match] = true;
		if (reorder) ordered.emplace_back((*left)[match], (*right)[match]);
	}
	for (ULONG i = 0; i < ordered.size(); ++i)
	{
		left->Replace(i, ordered[i].first);
		right->Replace(i, ordered[i].second);
	}
	return true;
}

BOOL
FColumnsEquivalent(CExpression *pexpr, const CColRef *pcrFirst,
				   const CColRef *pcrSecond)
{
	if (pcrFirst == pcrSecond)
	{
		return true;
	}
	CPropConstraint *ppc = pexpr->DerivePropertyConstraint();
	CColRefSet *pcrs = ppc->PcrsEquivClass(pcrFirst);
	return nullptr != pcrs && pcrs->FMember(pcrSecond);
}

BOOL
FEquivalentJoinEdges(CExpression *pexprLeft, CExpression *pexprRight,
					 const CColRefArray *pdrgpcrLeft,
					 const CColRefArray *pdrgpcrRight, ULONG ulFirst,
					 ULONG ulSecond)
{
	return FColumnsEquivalent(pexprLeft, (*pdrgpcrLeft)[ulFirst],
						  (*pdrgpcrLeft)[ulSecond]) &&
		   FColumnsEquivalent(pexprRight, (*pdrgpcrRight)[ulFirst],
						  (*pdrgpcrRight)[ulSecond]);
}

// Candidate validation is traversal-order independent only after all other
// source symbols have concrete bindings. A nested join whose sibling has not
// been visited yet simply retains its complete key vector.
BOOL
FAllOtherSourceSymbolsBound(const CDSLRule *prule,
						 const CDSLSymbol *psymLeft,
						 const CDSLSymbol *psymRight,
						 const CDSLModel *pmodel)
{
	CDSLSymbolArray *pdrgpsym = prule->PfragSrc()->Pdrgpsym();
	for (ULONG ul = 0; ul < pdrgpsym->Size(); ul++)
	{
		const CDSLSymbol *psym = (*pdrgpsym)[ul];
		if (psym != psymLeft && psym != psymRight &&
			nullptr == pmodel->PvalLookup(psym))
		{
			return false;
		}
	}
	return true;
}

BOOL
FConstraintsHoldWithJoinKeys(CMemoryPool *mp, const CDSLRule *prule,
						 const CDSLSymbol *psymLeft,
						 const CDSLSymbol *psymRight,
						 const CDSLModel *pmodel,
						 CColRefArray *pdrgpcrLeft,
						 CColRefArray *pdrgpcrRight)
{
	CAutoRef<CDSLModel> probe(GPOS_NEW(mp) CDSLModel(mp));
	CDSLSymbolArray *symbols = prule->PfragSrc()->Pdrgpsym();
	for (ULONG i = 0; i < symbols->Size(); ++i)
	{
		const CDSLSymbol *symbol = (*symbols)[i];
		CRefCount *value = symbol == psymLeft ? pdrgpcrLeft :
			symbol == psymRight ? pdrgpcrRight : pmodel->PvalLookup(symbol);
		if (!value || !probe->FBind(symbol, value)) return false;
	}
	return CDSLConstraintChecker(mp).FCheck(prule, probe.Value());
}

enum class EOrientation { Incomplete, Rejected, Valid };

// A nested match may still be missing a sibling's symbols. Only a complete
// rejection can let a different orientation override the original one.
EOrientation
CheckOrientation(CMemoryPool *mp, const CDSLRule *rule, const CDSLOp *pattern,
				 const CDSLModel *model, CExpression *left, CExpression *right,
				 CColRefArray *leftKeys, CColRefArray *rightKeys)
{
	const auto *leftSymbol = (*pattern->Pdrgpsym())[0];
	const auto *rightSymbol = (*pattern->Pdrgpsym())[1];
	CAutoRef<CDSLModel> probe(GPOS_NEW(mp) CDSLModel(mp));
	auto *symbols = rule->PfragSrc()->Pdrgpsym();
	for (ULONG i = 0; i < symbols->Size(); ++i)
	{
		const auto *symbol = (*symbols)[i];
		if (symbol == leftSymbol || symbol == rightSymbol) continue;
		CRefCount *value = model->PvalLookup(symbol);
		if (value && !probe->FBind(symbol, value)) return EOrientation::Incomplete;
	}

	CDSLMatcher matcher(mp, rule);
	if (!matcher.FMatch((*pattern)[0], left, probe.Value()) ||
		!matcher.FMatch((*pattern)[1], right, probe.Value()) ||
		!FAllOtherSourceSymbolsBound(rule, leftSymbol, rightSymbol, probe.Value()))
		return EOrientation::Incomplete;

	return FConstraintsHoldWithJoinKeys(mp, rule, leftSymbol, rightSymbol,
									   probe.Value(), leftKeys, rightKeys)
		? EOrientation::Valid : EOrientation::Rejected;
}

// Only collapse equalities proven equivalent in both children. Preserve the
// full key vector unless one representative per class satisfies the rule.
void
NarrowEquivalentJoinKeysByConstraints(
	CMemoryPool *mp, const CDSLRule *rule, const CDSLSymbol *leftSymbol,
	const CDSLSymbol *rightSymbol, CExpression *left, CExpression *right,
	const CDSLModel *model, CColRefArray *leftKeys, CColRefArray *rightKeys)
{
	if (!rule || leftKeys->Size() < 2 ||
		!FAllOtherSourceSymbolsBound(rule, leftSymbol, rightSymbol, model) ||
		FConstraintsHoldWithJoinKeys(mp, rule, leftSymbol, rightSymbol, model,
									 leftKeys, rightKeys))
		return;

	std::vector<std::vector<ULONG>> groups;
	for (ULONG edge = 0; edge < leftKeys->Size(); ++edge)
	{
		auto group = groups.begin();
		while (group != groups.end() &&
			   !FEquivalentJoinEdges(left, right, leftKeys, rightKeys, group->front(), edge))
			++group;
		if (group == groups.end()) groups.push_back({edge});
		else group->push_back(edge);
	}
	if (groups.size() == leftKeys->Size()) return;

	// Reuse the same two non-owning vectors for all candidate combinations.
	CAutoRef<CColRefArray> lhs(GPOS_NEW(mp) CColRefArray(mp));
	CAutoRef<CColRefArray> rhs(GPOS_NEW(mp) CColRefArray(mp));
	auto tryKeys = [&](auto &self, ULONG depth) -> BOOL {
		if (depth == groups.size())
			return FConstraintsHoldWithJoinKeys(mp, rule, leftSymbol, rightSymbol,
												 model, lhs.Value(), rhs.Value());
		for (ULONG edge : groups[depth])
		{
			lhs->Append((*leftKeys)[edge]);
			rhs->Append((*rightKeys)[edge]);
			if (self(self, depth + 1)) return true;
			lhs->RemoveLast();
			rhs->RemoveLast();
		}
		return false;
	};
	if (!tryKeys(tryKeys, 0)) return;
	leftKeys->Clear();
	rightKeys->Clear();
	leftKeys->AppendArray(lhs.Value());
	rightKeys->AppendArray(rhs.Value());
}
}  // namespace

BOOL
CDSLJoinMatcher::FMatchKeys(const CDSLOp *pattern, CExpression *join, CDSLModel *model) const
{
	const auto &symbols = *pattern->Pdrgpsym();
	const ULONG count = symbols.Size();
	const BOOL withResidual = 5 == count || 7 == count;
	const BOOL withOutput = 4 == count || 7 == count;
	CExpression *left = (*join)[0], *right = (*join)[1], *predicate = (*join)[2];
	if (m_prule && m_prule->FUsesTypedBindings())
	{
		const auto *lhs = left->DeriveOutputColumns();
		const auto *rhs = right->DeriveOutputColumns();
		CColRefSetIter used(*predicate->DeriveUsedColumns());
		while (used.Advance())
			if (!lhs->FMember(used.Pcr()) && !rhs->FMember(used.Pcr())) return false;
	}

	CAutoRef<CColRefArray> lhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CColRefArray> rhs(GPOS_NEW(m_mp) CColRefArray(m_mp));
	CAutoRef<CExpressionArray> residual(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	CAutoRef<CExpressionArray> equalities(GPOS_NEW(m_mp) CExpressionArray(m_mp));
	auto split = [&]() {
		// An equality-only rule must never silently discard an extra filter.
		return CDSLMatchView::FSplitJoinPredicate(m_mp, predicate, left, lhs.Value(),
					rhs.Value(), residual.Value(), equalities.Value()) &&
			   (withResidual || 0 == residual->Size());
	};
	if (!split()) return false;

	const auto *expectedLeft = PdrgpcrExpectedJoinKeys(m_prule, symbols[0], model);
	const auto *expectedRight = PdrgpcrExpectedJoinKeys(m_prule, symbols[1], model);
	const BOOL direct = FAlignJoinKeys(expectedLeft, expectedRight, lhs.Value(), rhs.Value(), true);
	if (EdslopInnerJoin == pattern->Edslop() &&
		FAlignJoinKeys(expectedLeft, expectedRight, rhs.Value(), lhs.Value(), false))
	{
		const BOOL reverse = !direct || (m_prule &&
			EOrientation::Rejected == CheckOrientation(m_mp, m_prule, pattern, model,
									left, right, lhs.Value(), rhs.Value()) &&
			EOrientation::Valid == CheckOrientation(m_mp, m_prule, pattern, model,
									right, left, rhs.Value(), lhs.Value()));
		if (reverse)
		{
			std::swap(left, right);
			lhs->Clear();
			rhs->Clear();
			residual->Clear();
			equalities->Clear();
			if (!split() ||
				!FAlignJoinKeys(expectedLeft, expectedRight, lhs.Value(), rhs.Value(), true))
				return false;
		}
	}

	if (!m_pmatcher->FMatch((*pattern)[0], left, model) ||
		!m_pmatcher->FMatch((*pattern)[1], right, model))
		return false;

	// Equivalence classes depend on the child bindings. A residual makes
	// narrowing unsafe, even if it leaves the same number of key columns.
	if (0 == residual->Size())
		NarrowEquivalentJoinKeysByConstraints(m_mp, m_prule, symbols[0], symbols[1],
											  left, right, model, lhs.Value(), rhs.Value());
	if (!model->FBind(symbols[0], lhs.Value()) || !model->FBind(symbols[1], rhs.Value()))
		return false;
	if (withOutput)
	{
		CAutoRef<CColRefArray> output(join->DeriveOutputColumns()->Pdrgpcr(m_mp));
		if (!model->FBind(symbols[2], output.Value()) || !model->FBind(symbols[3], output.Value()))
			return false;
	}
	if (withResidual)
	{
		if (0 == residual->Size()) return false;
		CAutoRef<CExpression> rest(CPredicateUtils::PexprConjunction(m_mp, residual.Reset()));
		const ULONG offset = withOutput ? 4 : 2;
		// Legacy keyed joins capture just the two intersections. Typed joins
		// have already checked the full predicate's scope above.
		CColRefArray *l, *r;
		(void) CDSLColumnDomain::FJoinDependencies(m_mp, rest.Value(), left, right, &l, &r);
		CAutoRef<CColRefArray> leftDeps(l), rightDeps(r);
		if (!m_pmatcher->FMatchPredicate(symbols[offset], rest.Value(), model) ||
			!model->FBind(symbols[offset + 1], l) || !model->FBind(symbols[offset + 2], r))
			return false;
	}

	if (!model->FSetJoinPred(symbols[0], symbols[1], predicate)) return false;
	CAutoRef<CExpression> keys(CPredicateUtils::PexprConjunction(m_mp, equalities.Reset()));
	return model->FSetJoinPred(symbols[0], symbols[1], keys.Value(), true);
}
