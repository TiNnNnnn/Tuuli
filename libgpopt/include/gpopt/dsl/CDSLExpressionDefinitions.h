//---------------------------------------------------------------------------
// One output-indexed definition graph for typed bindings and legacy constraints.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLExpressionDefinitions_H
#define GPOPT_CDSLExpressionDefinitions_H

#include <vector>

#include "gpos/base.h"

#include "gpopt/dsl/CDSLRule.h"
#include "libdsl/CDSLBindingSignatures.h"

namespace gpopt
{
using namespace gpos;

class CDSLExpressionDefinitions : public CDSLBindingSignatures
{
public:
	enum EBinding
	{
		ELegacy,
		EMatch,
		EBuild
	};
	class CDefinition
	{
	private:
		using COperandArray =
			CDynamicPtrArray<const CDSLSymbol, CleanupNULL>;

		EDslExpressionKind m_edslexpr;
		EBinding m_binding;
		const CDSLSymbol *m_psymOutput;
		COperandArray *m_pdrgpsymOperands;

	public:
		CDefinition(const CDefinition &) = delete;
		CDefinition(CMemoryPool *mp, EDslExpressionKind edslexpr,
					const CDSLSymbol *psymOutput,
					const CDSLSymbolArray *pdrgpsymDefinition,
					EBinding binding = ELegacy);
		~CDefinition();

		EDslExpressionKind Edslexpr() const { return m_edslexpr; }
		EBinding Binding() const { return m_binding; }
		const CDSLSymbol *PsymOutput() const { return m_psymOutput; }
		ULONG Arity() const { return m_pdrgpsymOperands->Size(); }
		const CDSLSymbol *PsymOperand(ULONG ul) const
		{
			return (*m_pdrgpsymOperands)[ul];
		}
	};

private:
	using CDefinitionIndex =
		CDynamicPtrArray<const CDefinition, CleanupNULL>;
	using CDefinitionArray = CDynamicPtrArray<CDefinition, CleanupDelete>;

	void ImportLegacyDefinitions(CMemoryPool *mp, const CDSLConstraintArray *constraints);

	// Direct peers only, in declaration order. Strict V2 never allocates this index.
	std::vector<std::vector<const CDSLSymbol *>> m_equalityPeers;
	BOOL m_hasLegacyLists = false;
	CDefinitionIndex *m_pdrgpdefByOutput;
	CDefinitionArray *m_pdrgpdefDefinitions;

public:
	CDSLExpressionDefinitions(const CDSLExpressionDefinitions &) = delete;

	CDSLExpressionDefinitions(CMemoryPool *mp,
						   const CDSLConstraintArray *pdrgpcon);
	~CDSLExpressionDefinitions();

	// Return the unique typed expression definition for output, or NULL.
	const CDefinition *Pdef(
		const CDSLSymbol *psymOutput) const;
	// Follow typed references only; stop at a capture or a real constructor.
	const CDSLSymbol *PsymRefRoot(const CDSLSymbol *symbol) const;
	ULONG UlDefinitions() const { return m_pdrgpdefDefinitions->Size(); }
	const CDefinition *PdefAt(ULONG ul) const
	{
		return (*m_pdrgpdefDefinitions)[ul];
	}

	// True when operand occurs in output's transitive definition tree.
	BOOL FUses(const CDSLSymbol *psymOutput,
			   const CDSLSymbol *psymOperand) const;

	// Parser-only construction, before the owning rule becomes immutable.
	// Uses the same typed graph as legacy definitions, never a constraint.
	BOOL FAppendBinding(CMemoryPool *mp, EDslExpressionKind kind,
						EBinding binding, const CDSLSymbolArray *symbols);
	BOOL FHasBindings() const;
	BOOL FHasLegacyEqualities() const { return !m_equalityPeers.empty(); }
	const std::vector<const CDSLSymbol *> *EqualityPeers(const CDSLSymbol *symbol) const
	{
		if (symbol && symbol->Id() < m_equalityPeers.size())
		{
			const auto &peers = m_equalityPeers[symbol->Id()];
			if (!peers.empty()) return &peers;
		}
		return nullptr;
	}
	BOOL FHasLegacyLists() const { return m_hasLegacyLists; }
	// Only source-side structure restricts matching views; target builders do not.
	BOOL FHasMatchBindings() const;
	// Necessary condition only. Follow source captures through transparent wrappers.
	enum ESubquery
	{
		EsqNone = 0,
		EsqScalar = 1,
		EsqExists = 2,
		EsqAny = 4,
		EsqAll = 8,
		EsqUnspecified = EsqScalar | EsqExists | EsqAny | EsqAll
	};
	ESubquery RequiredSubquery(const CDSLSymbol *symbol) const;
	void OsPrintBindings(IOstream &os, BOOL separator) const;

	// Reject duplicate definitions and cycles before a rule is admitted.
	static BOOL FValidLegacyDefinitions(const CDSLConstraintArray *pdrgpcon);
};
}  // namespace gpopt

#endif  // !GPOPT_CDSLExpressionDefinitions_H
