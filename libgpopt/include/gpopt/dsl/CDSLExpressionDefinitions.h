//---------------------------------------------------------------------------
// One output-indexed definition graph for typed bindings and legacy constraints.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLExpressionDefinitions_H
#define GPOPT_CDSLExpressionDefinitions_H

#include <vector>

#include "gpos/base.h"

#include "gpopt/dsl/CDSLRule.h"

namespace gpopt
{
using namespace gpos;

enum EDslExpressionKind
{
	EdslexprAnd = 0,
	EdslexprNullSafeEq,
	EdslexprExists,
	EdslexprNotExists,
	EdslexprAny,
	EdslexprAll,
	EdslexprCompare,
	EdslexprScalarSubquery,
	EdslexprNulls,
	EdslexprNotTrue,
	EdslexprNot,
	EdslexprRef,
	EdslexprOr,
	EdslexprItem,
	EdslexprBoolValue,
	EdslexprCase,
	EdslexprValueBool,
	EdslexprCall,
	EdslexprArgs,
	EdslexprColumn,
	EdslexprScalarDeps,
	EdslexprConcat,
	EdslexprContext,
	EdslexprSentinel
};

class CDSLExpressionDefinitions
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

	BOOL m_hasLegacyEqualities = false;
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
	BOOL FHasLegacyEqualities() const { return m_hasLegacyEqualities; }
	BOOL FHasLegacyLists() const { return m_hasLegacyLists; }
	// Only source-side structure restricts matching views; target builders do not.
	BOOL FHasMatchBindings() const;
	// Public constructors only; legacy constraints have different signatures.
	struct SBindingSignature
	{
		EDslExpressionKind kind;
		const CHAR *name;
		ULONG arity;
		EDslSymbolKind types[5];  // Result first, then operands.
	};
	static const SBindingSignature *PsigBinding(const CHAR *name, ULONG arity,
		const std::vector<EDslSymbolKind> &types = {});
	static const SBindingSignature *PsigBinding(EDslExpressionKind kind,
		ULONG arity, const std::vector<EDslSymbolKind> &types = {});
	static const CHAR *SzBindingName(EDslExpressionKind kind);
	void OsPrintBindings(IOstream &os, BOOL separator) const;

	// Reject duplicate definitions and cycles before a rule is admitted.
	static BOOL FValidLegacyDefinitions(const CDSLConstraintArray *pdrgpcon);
};
}  // namespace gpopt

#endif  // !GPOPT_CDSLExpressionDefinitions_H
