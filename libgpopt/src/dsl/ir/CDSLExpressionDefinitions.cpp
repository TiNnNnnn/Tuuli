//---------------------------------------------------------------------------
// One output-indexed definition graph for typed bindings and legacy constraints.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLExpressionDefinitions.h"

#include <cstring>
#include <unordered_set>

using namespace gpopt;

namespace
{
BOOL
FUsesRecursive(const CDSLExpressionDefinitions *pexprdefs,
			   const CDSLSymbol *psymOutput,
			   const CDSLSymbol *psymOperand,
			   std::unordered_set<const CDSLSymbol *> *psetVisited)
{
	if (psymOutput == psymOperand)
	{
		return true;
	}
	if (!psetVisited->insert(psymOutput).second)
	{
		return false;
	}
	const CDSLExpressionDefinitions::CDefinition *pdef =
		pexprdefs->Pdef(psymOutput);
	if (nullptr == pdef)
	{
		return false;
	}
	for (ULONG ul = 0; ul < pdef->Arity(); ul++)
	{
		if (FUsesRecursive(pexprdefs, pdef->PsymOperand(ul), psymOperand,
						   psetVisited))
		{
			return true;
		}
	}
	return false;
}

}  // namespace

CDSLExpressionDefinitions::CDefinition::CDefinition(
	CMemoryPool *mp, EDslExpressionKind edslexpr, const CDSLSymbol *psymOutput,
	const CDSLSymbolArray *pdrgpsymDefinition, EBinding binding)
	: m_edslexpr(edslexpr),
	  m_binding(binding),
	  m_psymOutput(psymOutput),
	  m_pdrgpsymOperands(GPOS_NEW(mp) COperandArray(mp))
{
	GPOS_ASSERT(EdslexprSentinel != edslexpr);
	GPOS_ASSERT(nullptr != psymOutput);
	GPOS_ASSERT(nullptr != pdrgpsymDefinition);
	for (ULONG ul = 1; ul < pdrgpsymDefinition->Size(); ul++)
	{
		m_pdrgpsymOperands->Append((*pdrgpsymDefinition)[ul]);
	}
}

CDSLExpressionDefinitions::CDefinition::~CDefinition()
{
	m_pdrgpsymOperands->Release();
}

CDSLExpressionDefinitions::CDSLExpressionDefinitions(
	CMemoryPool *mp, const CDSLConstraintArray *pdrgpcon)
	: m_pdrgpdefByOutput(GPOS_NEW(mp) CDefinitionIndex(mp)),
	  m_pdrgpdefDefinitions(GPOS_NEW(mp) CDefinitionArray(mp))
{
	if (nullptr != pdrgpcon) ImportLegacyDefinitions(mp, pdrgpcon);
}

CDSLExpressionDefinitions::~CDSLExpressionDefinitions()
{
	m_pdrgpdefByOutput->Release();
	m_pdrgpdefDefinitions->Release();
}

BOOL
CDSLExpressionDefinitions::FAppendBinding(CMemoryPool *mp,
										  EDslExpressionKind kind,
										  EBinding binding,
										  const CDSLSymbolArray *symbols)
{
	if ((EMatch != binding && EBuild != binding) ||
		(EdslexprContext == kind && nullptr != symbols &&
		 symbols->Size() != (EMatch == binding ? 2 : 3)) ||
		(EMatch == binding && EdslexprRef == kind) || nullptr == symbols ||
		0 == symbols->Size())
	{
		return false;
	}
	std::vector<EDslSymbolKind> types;
	for (ULONG i = 0; i < symbols->Size(); ++i) types.push_back((*symbols)[i]->Esymkind());
	const auto *signature = PsigBinding(kind, symbols->Size() - 1, types);
	if (EdslexprRef == kind ? 2 != symbols->Size() : nullptr == signature)
	{
		return false;
	}
	const CDSLSymbol *output = (*symbols)[0];
	const auto output_kind =
		nullptr == signature ? output->Esymkind() : signature->types[0];
	if (output_kind >= EdslsymSentinel || output_kind != output->Esymkind() ||
		nullptr != Pdef(output))
	{
		return false;
	}
	for (ULONG i = 1; i < symbols->Size(); i++)
	{
		const auto expected = nullptr == signature ? output->Esymkind() : signature->types[i];
		if (expected != (*symbols)[i]->Esymkind() ||
			FUses((*symbols)[i], output))
		{
			return false;
		}
	}
	CDefinition *def =
		GPOS_NEW(mp) CDefinition(mp, kind, output, symbols, binding);
	m_pdrgpdefDefinitions->Append(def);
	while (output->Id() >= m_pdrgpdefByOutput->Size())
	{
		m_pdrgpdefByOutput->Append(nullptr);
	}
	m_pdrgpdefByOutput->Replace(output->Id(), def);
	return true;
}

BOOL
CDSLExpressionDefinitions::FHasBindings() const
{
	for (ULONG i = 0; i < UlDefinitions(); i++)
	{
		if (ELegacy != PdefAt(i)->Binding())
		{
			return true;
		}
	}
	return false;
}

CDSLExpressionDefinitions::ESubquery
CDSLExpressionDefinitions::RequiredSubquery(const CDSLSymbol *symbol) const
{
	for (const auto *def = Pdef(symbol);
		 nullptr != def && CDSLExpressionDefinitions::EMatch == def->Binding();
		 def = Pdef(def->PsymOperand(0)))
	{
		switch (def->Edslexpr())
		{
			case EdslexprAny: return EsqAny;
			case EdslexprAll: return EsqAll;
			case EdslexprExists: return EsqExists;
			case EdslexprScalarSubquery: return EsqScalar;
			case EdslexprContext:
			case EdslexprBoolValue:
			case EdslexprValueBool:
			case EdslexprNot:
				break;
			default:
				return EsqNone;
		}
	}
	return EsqNone;
}

BOOL
CDSLExpressionDefinitions::FHasMatchBindings() const
{
	for (ULONG i = 0; i < UlDefinitions(); ++i)
	{
		const CDefinition *definition = PdefAt(i);
		if (EMatch == definition->Binding())
			return true;
	}
	return false;
}

void
CDSLExpressionDefinitions::OsPrintBindings(IOstream &os, BOOL separator) const
{
	for (ULONG i = 0; i < UlDefinitions(); i++)
	{
		const CDefinition *def = PdefAt(i);
		if (ELegacy == def->Binding())
		{
			continue;
		}
		if (separator)
		{
			os << ";";
		}
		separator = true;
		if (EBuild == def->Binding())
		{
			os << def->PsymOutput()->PstrName()->GetBuffer() << " := ";
		}
		if (EdslexprRef != def->Edslexpr())
		{
			const CHAR *name = SzBindingName(def->Edslexpr());
			GPOS_ASSERT(nullptr != name);
			os << name << '(';
		}
		for (ULONG operand = 0; operand < def->Arity(); operand++)
		{
			if (0 != operand)
				os << ",";
			os << def->PsymOperand(operand)->PstrName()->GetBuffer();
		}
		if (EdslexprRef != def->Edslexpr())
		{
			os << ")";
		}
		if (EMatch == def->Binding())
		{
			os << " := " << def->PsymOutput()->PstrName()->GetBuffer();
		}
	}
}

const CDSLExpressionDefinitions::CDefinition *
CDSLExpressionDefinitions::Pdef(
	const CDSLSymbol *psymOutput) const
{
	if (nullptr == psymOutput ||
		psymOutput->Id() >= m_pdrgpdefByOutput->Size())
	{
		return nullptr;
	}
	return (*m_pdrgpdefByOutput)[psymOutput->Id()];
}

BOOL
CDSLExpressionDefinitions::FUses(const CDSLSymbol *psymOutput,
								 const CDSLSymbol *psymOperand) const
{
	if (nullptr == psymOutput || nullptr == psymOperand)
	{
		return false;
	}
	std::unordered_set<const CDSLSymbol *> setVisited;
	return FUsesRecursive(this, psymOutput, psymOperand, &setVisited);
}

const CDSLSymbol *
CDSLExpressionDefinitions::PsymRefRoot(const CDSLSymbol *symbol) const
{
	// The parser rejects cycles; keep the walk bounded for internal callers.
	for (ULONG i = 0; i < UlDefinitions(); ++i)
	{
		const auto *definition = Pdef(symbol);
		if (nullptr == definition || EBuild != definition->Binding() ||
			EdslexprRef != definition->Edslexpr()) break;
		symbol = definition->PsymOperand(0);
	}
	return symbol;
}
