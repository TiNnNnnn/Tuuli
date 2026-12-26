// Import historical constraint constructors into the rule's expression graph.
#include "gpopt/dsl/CDSLExpressionDefinitions.h"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

using namespace gpopt;

namespace
{
EDslExpressionKind
EdslexprKind(const CDSLConstraint *pcon)
{
	if (nullptr == pcon)
	{
		return EdslexprSentinel;
	}
	switch (pcon->Edslcon())
	{
		case EdslconPredicateAnd:
			return EdslexprAnd;
		case EdslconPredicateNullSafeEq:
			return EdslexprNullSafeEq;
		case EdslconExprNulls:
			return EdslexprNulls;
		case EdslconPredicateNotTrue:
			return EdslexprNotTrue;
		case EdslconPredicateNot:
			return EdslexprNot;
		default:
			return EdslexprSentinel;
	}
}

const CDSLSymbol *
PsymOutput(const CDSLConstraint *pcon)
{
	const EDslExpressionKind edslexpr = EdslexprKind(pcon);
	if (EdslexprSentinel == edslexpr || nullptr == pcon->Pdrgpsym() ||
		CDSLConstraintKindTable::UlArity(pcon->Edslcon()) != pcon->Pdrgpsym()->Size())
	{
		return nullptr;
	}
	return (*pcon->Pdrgpsym())[0];
}

BOOL
FHasCycle(const CDSLSymbol *psym,
		  const std::unordered_map<const CDSLSymbol *, const CDSLConstraint *>
			  &definitions,
		  std::unordered_set<const CDSLSymbol *> *psetVisiting,
		  std::unordered_set<const CDSLSymbol *> *psetComplete)
{
	if (psetComplete->find(psym) != psetComplete->end())
	{
		return false;
	}
	if (!psetVisiting->insert(psym).second)
	{
		return true;
	}
	auto it = definitions.find(psym);
	if (it != definitions.end())
	{
		CDSLSymbolArray *pdrgpsym = it->second->Pdrgpsym();
		for (ULONG ul = 1; ul < pdrgpsym->Size(); ul++)
		{
			if (FHasCycle((*pdrgpsym)[ul], definitions, psetVisiting,
						  psetComplete))
			{
				return true;
			}
		}
	}
	psetVisiting->erase(psym);
	psetComplete->insert(psym);
	return false;
}
}  // namespace

void
CDSLExpressionDefinitions::ImportLegacyDefinitions(CMemoryPool *mp,
	const CDSLConstraintArray *pdrgpcon)
{
	GPOS_ASSERT(FValidLegacyDefinitions(pdrgpcon));
	ULONG ulMaxId = 0;
	BOOL fHasDefinition = false;
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		const auto kind = pcon->Edslcon();
		if (EdslsymSentinel != CDSLConstraintKindTable::EsymkindEquality(kind) &&
			pcon->Pdrgpsym()->Size() == 2)
		{
			const auto *a = (*pcon->Pdrgpsym())[0];
			const auto *b = (*pcon->Pdrgpsym())[1];
			const auto last = std::max(a->Id(), b->Id());
			if (last >= m_equalityPeers.size()) m_equalityPeers.resize(last + 1);
			m_equalityPeers[a->Id()].push_back(b);
			if (a != b) m_equalityPeers[b->Id()].push_back(a);
		}
		m_hasLegacyLists |= EdslconExprConcat == kind || EdslconExprSplit == kind || EdslconExprNulls == kind;
		const CDSLSymbol *psym = PsymOutput(pcon);
		if (nullptr == psym)
		{
			continue;
		}
		fHasDefinition = true;
		ulMaxId = std::max(ulMaxId, psym->Id());
		m_pdrgpdefDefinitions->Append(GPOS_NEW(mp) CDefinition(
			mp, EdslexprKind(pcon), psym, pcon->Pdrgpsym()));
	}
	for (ULONG ul = 0; fHasDefinition && ul <= ulMaxId; ul++)
	{
		m_pdrgpdefByOutput->Append(nullptr);
	}
	for (ULONG ul = 0; ul < m_pdrgpdefDefinitions->Size(); ul++)
	{
		const CDefinition *pdef = (*m_pdrgpdefDefinitions)[ul];
		m_pdrgpdefByOutput->Replace(pdef->PsymOutput()->Id(), pdef);
	}
}

BOOL
CDSLExpressionDefinitions::FValidLegacyDefinitions(const CDSLConstraintArray *pdrgpcon)
{
	if (nullptr == pdrgpcon)
	{
		return false;
	}
	std::unordered_map<const CDSLSymbol *, const CDSLConstraint *> definitions;
	for (ULONG ul = 0; ul < pdrgpcon->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*pdrgpcon)[ul];
		const CDSLSymbol *psym = PsymOutput(pcon);
		if (nullptr != psym && !definitions.emplace(psym, pcon).second)
		{
			return false;
		}
	}
	std::unordered_set<const CDSLSymbol *> setVisiting;
	std::unordered_set<const CDSLSymbol *> setComplete;
	for (const auto &entry : definitions)
	{
		if (FHasCycle(entry.first, definitions, &setVisiting, &setComplete))
		{
			return false;
		}
	}
	return true;
}

// Preserve the historical first source in constraint order. Mixed rules may
// reach that source through either an equality or a typed metadata reference.
void
CDSLRule::IndexLegacyOrigins()
{
	auto bind = [&](const CDSLSymbol *target, const CDSLSymbol *peer) {
		const auto *source = PsymBindingOrigin(peer);
		return target->Eside() == EdslsideTarget && source->Eside() == EdslsideSource &&
			FRecordOrigin(target, source);
	};
	BOOL changed;
	do
	{
		changed = false;
		for (ULONG i = 0; i < m_pdrgpcon->Size(); ++i)
		{
			const auto *constraint = (*m_pdrgpcon)[i];
			const auto *symbols = constraint->Pdrgpsym();
			if (symbols->Size() != 2 ||
				CDSLConstraintKindTable::EsymkindEquality(constraint->Edslcon()) == EdslsymSentinel)
				continue;
			changed |= bind((*symbols)[0], (*symbols)[1]);
			changed |= bind((*symbols)[1], (*symbols)[0]);
		}
		for (ULONG i = 0; i < m_pexprdefs->UlDefinitions(); ++i)
		{
			const auto *def = m_pexprdefs->PdefAt(i);
			if (def->Binding() == CDSLExpressionDefinitions::EBuild &&
				def->Edslexpr() == EdslexprRef && def->PsymOutput()->Esymkind() != EdslsymPred)
				changed |= bind(def->PsymOutput(), def->PsymOperand(0));
		}
	} while (changed);
}
