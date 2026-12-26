//---------------------------------------------------------------------------
// Symbol identity belongs to the rule. Each stored value owns one reference.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLSymbolMap_H
#define GPOPT_CDSLSymbolMap_H

#include <array>

#include "gpos/base.h"
#include "gpos/common/CHashMap.h"
#include "gpopt/dsl/CDSLRule.h"

namespace gpopt
{
// Most match attempts need only a few of the possible binding maps.
template <class T, ULONG Capacity = 0>
class CDSLSymbolMap
{
	using Map = gpos::CHashMap<CDSLSymbol, T, gpos::HashPtr<CDSLSymbol>,
		gpos::EqualPtr<CDSLSymbol>, gpos::CleanupNULL<CDSLSymbol>, gpos::CleanupRelease<T>>;
	struct Entry
	{
		const CDSLSymbol *key;
		T *value;
	};
	std::array<Entry, Capacity> m_local;
	ULONG m_used = 0;
	Map *m_map = nullptr;

public:
	CDSLSymbolMap() = default;
	CDSLSymbolMap(const CDSLSymbolMap &) = delete;
	CDSLSymbolMap &operator=(const CDSLSymbolMap &) = delete;
	~CDSLSymbolMap()
	{
		for (ULONG i = 0; i < m_used; ++i) m_local[i].value->Release();
		gpos::CRefCount::SafeRelease(m_map);
	}

	ULONG Size() const { return m_used + (m_map ? m_map->Size() : 0); }
	T *Find(const CDSLSymbol *symbol) const
	{
		for (ULONG i = 0; i < m_used; ++i)
			if (m_local[i].key == symbol) return m_local[i].value;
		return m_map ? m_map->Find(symbol) : nullptr;
	}

	// Consume one reference, including on a conflicting insert.
	BOOL Insert(gpos::CMemoryPool *mp, const CDSLSymbol *symbol, T *value)
	{
		if (Find(symbol))
		{
			value->Release();
			return false;
		}
		if (m_used < Capacity)
			m_local[m_used++] = {symbol, value};
		else
		{
			if (!m_map) m_map = GPOS_NEW(mp) Map(mp);
			m_map->InsertUnique(const_cast<CDSLSymbol *>(symbol), value);
		}
		return true;
	}

	// Inserts append to local storage, then to the hash map's key list.
	template <class Check>
	BOOL FAll(Check check, ULONG first = 0) const
	{
		GPOS_ASSERT(first <= Size());
		for (ULONG i = first; i < m_used; ++i)
			if (!check(m_local[i].key, m_local[i].value)) return false;
		if (!m_map) return true;
		const auto *keys = m_map->GetKeys();
		for (ULONG i = first > m_used ? first - m_used : 0; i < keys->Size(); ++i)
		{
			const auto *key = (*keys)[i];
			if (!check(key, m_map->Find(key))) return false;
		}
		return true;
	}
};
}  // namespace gpopt

#endif  // GPOPT_CDSLSymbolMap_H
