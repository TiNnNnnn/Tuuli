//---------------------------------------------------------------------------
// Symbol identity belongs to the rule. Each stored value owns one reference.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLSymbolMap_H
#define GPOPT_CDSLSymbolMap_H

#include "gpos/base.h"
#include "gpos/common/CHashMap.h"
#include "gpopt/dsl/CDSLRule.h"

namespace gpopt
{
// Most match attempts need only a few of the possible binding maps.
template <class T>
class CDSLSymbolMap
{
	using Map = gpos::CHashMap<CDSLSymbol, T, gpos::HashPtr<CDSLSymbol>,
		gpos::EqualPtr<CDSLSymbol>, gpos::CleanupNULL<CDSLSymbol>, gpos::CleanupRelease<T>>;
	Map *m_map = nullptr;

public:
	CDSLSymbolMap() = default;
	CDSLSymbolMap(const CDSLSymbolMap &) = delete;
	CDSLSymbolMap &operator=(const CDSLSymbolMap &) = delete;
	~CDSLSymbolMap() { gpos::CRefCount::SafeRelease(m_map); }

	ULONG Size() const { return m_map ? m_map->Size() : 0; }
	T *Find(const CDSLSymbol *symbol) const { return m_map ? m_map->Find(symbol) : nullptr; }

	// Consume one reference, including on a conflicting insert.
	BOOL Insert(gpos::CMemoryPool *mp, const CDSLSymbol *symbol, T *value)
	{
		if (!m_map) m_map = GPOS_NEW(mp) Map(mp);
		if (m_map->Insert(const_cast<CDSLSymbol *>(symbol), value)) return true;
		value->Release();
		return false;
	}

	template <class Check>
	BOOL FAll(Check check) const
	{
		if (!m_map) return true;
		const auto *keys = m_map->GetKeys();
		for (ULONG i = 0; i < keys->Size(); ++i)
		{
			const auto *key = (*keys)[i];
			if (!check(key, m_map->Find(key))) return false;
		}
		return true;
	}
};
}  // namespace gpopt

#endif  // GPOPT_CDSLSymbolMap_H
