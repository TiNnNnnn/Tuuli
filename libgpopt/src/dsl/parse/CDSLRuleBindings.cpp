// Declare typed bindings, resolve their dependencies and validate both fragments.
#include "CDSLRuleBindings.h"

#include <unordered_set>

#include "gpopt/dsl/ir/CDSLOpTraversal.h"
#include "gpopt/dsl/CDSLExpressionDefinitions.h"

namespace gpopt::dslparser
{
namespace
{
auto
Bindings(dsl::DSLRuleParser::ConstraintsContext *ctx)
{
	return ctx ? ctx->binding() : std::vector<dsl::DSLRuleParser::BindingContext *>{};
}

BOOL
FOpContainsSymbol(const CDSLOp *op, const CDSLSymbol *symbol)
{
	if (nullptr == symbol)
		return false;
	return dslir::FAnyOp(op, [symbol](const CDSLOp &node) {
		const auto *ports = node.Pdrgpsym();
		for (ULONG i = 0; i < ports->Size(); ++i)
			if ((*ports)[i] == symbol) return true;
		return false;
	});
}

// These checks consume their operands after binding resolution.
BOOL
FBindingProperty(EDslConstraintKind kind)
{
	return EdslconErrorFree == kind || EdslconDeterministic == kind ||
		EdslconPredicateNullRejecting == kind || EdslconAttrsSub == kind ||
		EdslconAttrsNonEmpty == kind || EdslconTableShared == kind ||
		EdslconUnique == kind || EdslconCorrelationEquality == kind ||
		EdslconDepsDisjoint == kind;
}

// Runtime semantic checks bind target observations from the matched expression;
// they are not parser-side aliases or forward constructors.
BOOL
FDeferredSemanticConstraint(EDslConstraintKind kind)
{
	switch (kind)
	{
		case EdslconExprConcat:
		case EdslconExprSplit:
			return true;
		default:
			return false;
	}
}

// Expression bindings match native Boolean trees, SELECT lists and ON slots.
// Input remains an arbitrary relational subtree; these are supported template
// constructors, not a whitelist of rewrite identities.
BOOL
FBindingTree(const CDSLOp *op, BOOL source)
{
	// A consumer captures its eligible, column-remapped inline definition;
	// it is a source boundary, not a target CTE constructor.
	if (EdslopInput == op->Edslop() || EdslopEmpty == op->Edslop() ||
		(source && EdslopCTEConsumer == op->Edslop()))
	{
		return true;
	}
	if (EdslopCTEAnchor == op->Edslop())
	{
		return source && FBindingTree((*op)[0], source);
	}
	if (EdslopBind == op->Edslop())
		return !source && nullptr != op->Pdrgpsym() &&
			2 == op->Pdrgpsym()->Size() &&
			1 == op->UlChildren() && FBindingTree((*op)[0], source);
	const BOOL join = EdslopInnerJoin == op->Edslop() ||
		EdslopLeftJoin == op->Edslop() || EdslopFullJoin == op->Edslop() ||
		EdslopSemiJoin == op->Edslop() || EdslopAntiJoin == op->Edslop() ||
		EdslopAntiJoinNotIn == op->Edslop();
	const BOOL keyedJoin = EdslopInnerJoin == op->Edslop() ||
		EdslopLeftJoin == op->Edslop();
	const BOOL set = EdslopUnion == op->Edslop() ||
		EdslopIntersect == op->Edslop() || EdslopExcept == op->Edslop();
	const BOOL exists = EdslopExists == op->Edslop() ||
		EdslopNotExists == op->Edslop();
	const BOOL quantified = EdslopAny == op->Edslop() ||
		EdslopAll == op->Edslop();
	const BOOL apply = EdslopInnerApply == op->Edslop() ||
		EdslopLeftOuterApply == op->Edslop() || EdslopSemiApply == op->Edslop() ||
		EdslopAntiApply == op->Edslop() ||
		(source && EdslopAntiApplyNotIn == op->Edslop());
	if (nullptr == op->Pdrgpsym() ||
		!(join ? (3 == op->Pdrgpsym()->Size() ||
				  (keyedJoin && (2 == op->Pdrgpsym()->Size() ||
								 4 == op->Pdrgpsym()->Size() ||
								 5 == op->Pdrgpsym()->Size() ||
								 7 == op->Pdrgpsym()->Size())) ||
				  (EdslopAntiJoinNotIn == op->Edslop() && 6 == op->Pdrgpsym()->Size())) &&
				 2 == op->UlChildren()
			   : apply ? (4 == op->Pdrgpsym()->Size() ||
						 (EdslopAntiApplyNotIn != op->Edslop() &&
						  0 == op->Pdrgpsym()->Size())) && 2 == op->UlChildren()
			   // Source short forms retain the captured positional maps. A
			   // target must declare its output, with optional explicit input maps.
			   : set ? (4 == op->Pdrgpsym()->Size() ||
						 2 == op->Pdrgpsym()->Size() ||
						 (source && 0 == op->Pdrgpsym()->Size())) &&
						 2 == op->UlChildren()
			   : quantified ? 2 == op->Pdrgpsym()->Size() && 2 == op->UlChildren()
			   : exists ? (0 == op->Pdrgpsym()->Size() ||
						   (EdslopExists == op->Edslop() && 3 == op->Pdrgpsym()->Size())) &&
						  2 == op->UlChildren()
			   : EdslopInSubFilter == op->Edslop()
				   ? (1 == op->Pdrgpsym()->Size() || 5 == op->Pdrgpsym()->Size()) &&
					 2 == op->UlChildren()
			   : 1 == op->UlChildren() &&
				 ((((source && EdslopMaxOneRow == op->Edslop()) ||
				    (!source && EdslopAssertMaxOneRow == op->Edslop())) &&
				   0 == op->Pdrgpsym()->Size()) ||
				  (EdslopFilter == op->Edslop() &&
				   (2 == op->Pdrgpsym()->Size() || 3 == op->Pdrgpsym()->Size())) ||
				  ((EdslopCompute == op->Edslop() || EdslopProjectSet == op->Edslop()) &&
				   3 == op->Pdrgpsym()->Size()) ||
				  (EdslopLimit == op->Edslop() && 2 == op->Pdrgpsym()->Size()) ||
				  (EdslopAgg == op->Edslop() &&
				   (5 == op->Pdrgpsym()->Size() || 6 == op->Pdrgpsym()->Size())) ||
				  (EdslopSort == op->Edslop() &&
					(EdslsortAsc == op->Edslsort() || EdslsortDesc == op->Edslsort() ||
					 EdslsortSpec == op->Edslsort()) &&
				   1 == op->Pdrgpsym()->Size()) ||
				  ((EdslopWindowRows == op->Edslop() || EdslopRowNumber == op->Edslop()) &&
				   3 == op->Pdrgpsym()->Size()) ||
				  (EdslopWindowFrame == op->Edslop() && 4 == op->Pdrgpsym()->Size()) ||
				  (EdslopProj == op->Edslop() &&
				   (2 == op->Pdrgpsym()->Size() || 3 == op->Pdrgpsym()->Size())))))
	{
		return false;
	}
	for (ULONG i = 0; i < op->UlChildren(); i++)
	{
		if (!FBindingTree((*op)[i], source))
			return false;
	}
	return true;
}

}  // namespace

BOOL
FDeclareBindings(SBuildCtx &bctx, dsl::DSLRuleParser::ConstraintsContext *ctx,
				 CDSLFragment *source, CDSLFragment *target)
{
	if (EDslSyntax::V2 != bctx.syntax && (nullptr == ctx || ctx->binding().empty()))
	{
		if (bctx.requires_typed_list)
		{
			bctx.Fail("explicit projection lists require typed expression bindings");
			return false;
		}
		return true;
	}
	if (!FBindingTree(source->PopRoot(), true) ||
		!FBindingTree(target->PopRoot(), false))
	{
		bctx.Fail(
			"expression bindings support Input/Empty/Filter/Proj/Proj*/Compute/Agg/Sort/Limit/Window/WindowRows/RowNumber, source-only MaxOneRow/CTEConsumer/CTEAnchor/AntiApplyNotIn, target-only AssertMaxOneRow/Bind, single-/five-slot InSubFilter, zero-slot Exists/NotExists, predicate-form Exists, quantified Any/All, complete-predicate Join/InnerApply/LeftApply/SemiApply/AntiApply, keyed InnerJoin/LeftJoin with optional residual slots, comparison/qualifier AntiJoinNotIn and Set templates");
		return false;
	}
	// Constructor signatures declare types, not symbol-name prefixes. Source
	// captures precede target terms; references and overloads share inference.
	const auto bindings = Bindings(ctx);
	std::vector<dsl::DSLRuleParser::BindingContext *> pending;
	// Metadata outputs participate in type inference before aliases are declared.
	std::unordered_map<std::string, EDslSymbolKind> metadataTypes;
	for (auto *con : ctx ? ctx->constraint() : std::vector<dsl::DSLRuleParser::ConstraintContext *>{})
	{
		const auto kind = CDSLConstraintKindTable::Parse(con->ID()->getText().c_str());
		const auto symbols = con->SYMBOL();
		if (!CDSLConstraintKindTable::FBindingMetadata(kind) ||
			symbols.size() != CDSLConstraintKindTable::UlArity(kind)) continue;
		for (ULONG slot = 0; slot < symbols.size(); slot++)
		{
			const auto type = CDSLConstraintKindTable::EsymkindDerivedOutput(kind, slot);
			if (EdslsymSentinel != type) metadataTypes.emplace(symbols[slot]->getText(), type);
		}
	}
	auto knownType = [&](const std::string &name) {
		const auto known = bctx.symtab.find(name);
		if (bctx.symtab.end() != known) return known->second->Esymkind();
		const auto metadata = metadataTypes.find(name);
		return metadataTypes.end() == metadata ? EdslsymSentinel : metadata->second;
	};
	auto declare = [&](const std::string &name, EDslSymbolKind kind, BOOL match) {
		auto it = bctx.symtab.find(name);
		if (bctx.symtab.end() == it)
		{
			CDSLSymbol *symbol = GPOS_NEW(bctx.mp) CDSLSymbol(
				bctx.mp, kind, name.c_str(), bctx.next_id++,
				match ? EdslsideSource : EdslsideTarget);
			(match ? source : target)->Pdrgpsym()->Append(symbol);
			it = bctx.symtab.emplace(name, symbol).first;
		}
		if (kind != it->second->Esymkind() ||
			(match && EdslsideSource != it->second->Eside()))
		{
			bctx.Fail("invalid expression operand type or source capture of target symbol");
			return false;
		}
		return true;
	};
	for (BOOL match : {true, false})
	{
		for (auto *binding : bindings)
		{
			const BOOL isMatch =
				binding->getStart()->getType() == dsl::DSLRuleParser::ID;
			if (match == isMatch) pending.push_back(binding);
		}
	}
	// ponytail: O(n^2) dependency passes; index only if rule sizes warrant it.
	// A constructor may
	// publish types only after exactly one complete signature remains possible.
	while (!pending.empty())
	{
		const auto before = pending.size();
		for (auto it = pending.begin(); it != pending.end();)
		{
			auto *binding = *it;
			const BOOL match = binding->getStart()->getType() == dsl::DSLRuleParser::ID;
			const auto output = binding->SYMBOL(0)->getText();
			auto *call = binding->call();
			if (nullptr == call)
			{
				const auto input = binding->SYMBOL(1)->getText();
				auto kind = knownType(output);
				if (EdslsymSentinel == kind) kind = knownType(input);
				if (EdslsymSentinel == kind) { ++it; continue; }
				if (kind >= EdslsymSentinel || !declare(output, kind, false) ||
					!declare(input, kind, false)) return false;
				it = pending.erase(it);
				continue;
			}
			std::vector<EDslSymbolKind> types;

			types.push_back(knownType(output));
			for (auto *operand : call->SYMBOL()) types.push_back(knownType(operand->getText()));
			const auto *signature = CDSLExpressionDefinitions::PsigBinding(
				call->ID()->getText().c_str(), call->SYMBOL().size(), types);
			if (nullptr == signature)
			{
				++it;
				continue;
			}
			if (!declare(binding->SYMBOL(0)->getText(),
						 signature->types[0], match))
			{
				return false;
			}
			for (ULONG i = 0; i < call->SYMBOL().size(); ++i)
			{
				if (!declare(call->SYMBOL(i)->getText(), signature->types[i + 1], match))
				{
					return false;
				}
			}
			it = pending.erase(it);
		}
		if (before == pending.size())
		{
			bctx.Fail("unsupported, conflicting or ambiguous expression binding types");
			return false;
		}
	}
	return true;
}

BOOL
FBuildBindings(SBuildCtx &bctx, dsl::DSLRuleParser::ConstraintsContext *ctx,
			   CDSLFragment *source, CDSLFragment *target, ULONG sourceSymbols,
			   const CDSLConstraintArray *constraints,
			   CDSLExpressionDefinitions *definitions)
{
	if (EDslSyntax::V2 != bctx.syntax && (nullptr == ctx || ctx->binding().empty()))
	{
		return true;
	}
	const auto bindings = Bindings(ctx);
	using Definitions = CDSLExpressionDefinitions;
	std::unordered_set<const CDSLSymbol *> available;
	std::unordered_map<const CDSLSymbol *, const CDSLSymbol *> aliases;
	std::unordered_map<const CDSLSymbol *, const CDSLConstraint *> columnDerivations;
	std::vector<const CDSLConstraint *> columnChecks;
	std::vector<const CDSLConstraint *> deferredChecks;
	std::unordered_set<const CDSLSymbol *> constructed;
	for (auto *binding : bindings)
		if (binding->getStart()->getType() != dsl::DSLRuleParser::ID)
			constructed.insert(bctx.symtab.at(binding->SYMBOL(0)->getText()));
	for (ULONG i = 0; i < sourceSymbols; i++)
	{
		available.insert((*source->Pdrgpsym())[i]);
	}
	// Metadata, domain partitions and literals share the checked runtime
	// resolver. Other legacy constructions are not binding premises.
	for (ULONG i = 0; i < constraints->Size(); i++)
	{
		const CDSLConstraint *con = (*constraints)[i];
		const auto kind = con->Edslcon();
		if (CDSLConstraintKindTable::FBindingMetadata(kind))
		{
			columnChecks.push_back(con);
			continue;
		}
		// Property checks consume captured or constructed values; they never bind
		// one. The runtime checker must still establish the property.
		if (FBindingProperty(kind))
			continue;
		if (FDeferredSemanticConstraint(kind))
		{
			deferredChecks.push_back(con);
			for (ULONG slot = 0; slot < con->Pdrgpsym()->Size(); slot++)
				if (EdslsideTarget == (*con->Pdrgpsym())[slot]->Eside())
					available.insert((*con->Pdrgpsym())[slot]);
			continue;
		}
		BOOL sourcePremise = true;
		for (ULONG slot = 0; slot < con->Pdrgpsym()->Size(); slot++)
		{
			sourcePremise &=
				EdslsideSource == (*con->Pdrgpsym())[slot]->Eside() &&
				EdslsymSentinel == CDSLConstraintKindTable::EsymkindDerivedOutput(kind, slot);
		}
		if (sourcePremise)
			continue;  // Checked after capture matching; never produces a value.
		const auto expected = CDSLConstraintKindTable::EsymkindEquality(kind);
		if (EdslsymSentinel == expected || 2 != con->Pdrgpsym()->Size())
		{
			bctx.Fail(
				"expression bindings accept source premises and cross-side aliases");
			return false;
		}
		const CDSLSymbol *a = (*con->Pdrgpsym())[0], *b = (*con->Pdrgpsym())[1];
		if (a->Esymkind() != expected || b->Esymkind() != expected ||
			a->Eside() == b->Eside() ||
			!aliases.emplace(EdslsideTarget == a->Eside() ? a : b,
				EdslsideTarget == a->Eside() ? b : a).second)
		{
			bctx.Fail("invalid or duplicate cross-side alias");
			return false;
		}
	}
	for (const auto *con : columnChecks)
	{
		if (EdslconRankAttrs == con->Edslcon())
		{
			const auto *rank = (*con->Pdrgpsym())[1];
			// RankAttrs can allocate a target rank, but must not fill a missing
			// reference or hide a cycle in an explicit rank construction.
			if (EdslsideTarget == rank->Eside() && !aliases.count(rank) &&
				!constructed.count(rank)) available.insert(rank);
		}
		for (ULONG slot = 0; slot < con->Pdrgpsym()->Size(); slot++)
		{
			if (EdslsymSentinel == CDSLConstraintKindTable::EsymkindDerivedOutput(con->Edslcon(), slot)) continue;
			const auto *output = (*con->Pdrgpsym())[slot];
			// A domain partition is atomic: none of its outputs may overwrite a
			// capture or be supplied independently by an alias/construction.
			if (EdslconPredicateDomainSplit == con->Edslcon() &&
				(EdslsideSource == output->Eside() || aliases.count(output) || constructed.count(output)))
			{
				bctx.Fail("domain partition requires independent target outputs");
				return false;
			}
			// Ordinary metadata can check captures and cross-side aliases.
			if (EdslsideSource == output->Eside() || aliases.count(output)) continue;
			if (!columnDerivations.emplace(output, con).second)
			{
				bctx.Fail("target metadata symbol has multiple definitions");
				return false;
			}
		}
	}
	for (auto *binding : bindings)
	{
		const BOOL match =
			binding->getStart()->getType() == dsl::DSLRuleParser::ID;
		const auto *output = bctx.symtab.at(binding->SYMBOL(0)->getText());
		auto *call = binding->call();
		if (!match &&
			(EdslsideSource == output->Eside() || aliases.count(output) ||
			 columnDerivations.count(output)))
		{
			bctx.Fail(
				"expression construction cannot overwrite a source, alias or column derivation");
			return false;
		}
		CDSLSymbolArray *symbols = GPOS_NEW(bctx.mp) CDSLSymbolArray(bctx.mp);
		const_cast<CDSLSymbol *>(output)->AddRef();
		symbols->Append(const_cast<CDSLSymbol *>(output));
		const auto operands = nullptr != call ? call->SYMBOL() :
			std::vector<antlr4::tree::TerminalNode *>{binding->SYMBOL(1)};
		for (auto *operand : operands)
		{
			CDSLSymbol *right = bctx.symtab.at(operand->getText());
			right->AddRef();
			symbols->Append(right);
		}
		// FDeclareBindings already checked the public signature and types.
		std::vector<EDslSymbolKind> types;
		for (ULONG i = 0; i < symbols->Size(); ++i) types.push_back((*symbols)[i]->Esymkind());
		const auto *signature = nullptr == call ? nullptr : Definitions::PsigBinding(
			call->ID()->getText().c_str(), operands.size(), types);
		GPOS_ASSERT(nullptr == call || nullptr != signature);
		if (match && nullptr != signature &&
			(EdslexprScalarDeps == signature->kind ||
			 EdslexprNulls == signature->kind))
		{
			bctx.Fail("this constructor supports target bindings only");
			symbols->Release();
			return false;
		}
		const BOOL valid = definitions->FAppendBinding(
			bctx.mp, nullptr == call ? EdslexprRef :
				nullptr == signature ? EdslexprSentinel : signature->kind,
			match ? Definitions::EMatch : Definitions::EBuild, symbols);
		symbols->Release();
		if (!valid)
		{
			bctx.Fail("duplicate or cyclic expression binding");
			return false;
		}
	}
	// Replugging requires the occurrence witness, not merely an equal scalar.
	for (ULONG i = 0; i < definitions->UlDefinitions(); ++i)
	{
		const auto *def = definitions->PdefAt(i);
		if (EdslexprContext != def->Edslexpr() || Definitions::EBuild != def->Binding()) continue;
		const auto *origin = definitions->Pdef(definitions->PsymRefRoot(def->PsymOperand(0)));
		if (nullptr == origin || EdslexprContext != origin->Edslexpr() ||
			Definitions::EMatch != origin->Binding())
		{
			bctx.Fail("Context construction requires a source Context occurrence capture");
			return false;
		}
	}
	// Dataflow, not declaration order, determines availability. Source matches
	// produce captures; target constructions consume them. Reject disconnected
	// patterns and undefined leaves instead of admitting non-executable rules.
	std::unordered_map<const CDSLSymbol *, const CDSLSymbol *> bindOutputs;
	const auto collectBindOutputs = [&](const auto &self, const CDSLOp *op) -> BOOL {
		if (EdslopBind == op->Edslop())
		{
			const auto *output = (*op->Pdrgpsym())[1];
			if (!available.count(output) && nullptr == definitions->Pdef(output) &&
				!columnDerivations.count(output) && !aliases.count(output) &&
				!bindOutputs.emplace(output, (*op->Pdrgpsym())[0]).second)
				return false;
		}
		for (ULONG i = 0; i < op->UlChildren(); ++i)
			if (!self(self, (*op)[i])) return false;
		return true;
	};
	if (!collectBindOutputs(collectBindOutputs, target->PopRoot()))
	{
		bctx.Fail("a deferred result column has multiple Bind producers");
		return false;
	}
	size_t previous;
	do
	{
		previous = available.size();
		for (const auto &entry : bindOutputs)
			if (available.count(entry.second)) available.insert(entry.first);
		for (const auto &alias : aliases)
		{
			if (available.count(alias.second))
				available.insert(alias.first);
		}
		for (const auto &entry : columnDerivations)
		{
			const auto *symbols = entry.second->Pdrgpsym();
			BOOL ready = true;
			for (ULONG i = 0; i < symbols->Size(); i++)
				if (EdslsymSentinel == CDSLConstraintKindTable::EsymkindDerivedOutput(entry.second->Edslcon(), i))
					ready &= 0 != available.count((*symbols)[i]);
			if (ready) available.insert(entry.first);
		}
		for (ULONG i = 0; i < definitions->UlDefinitions(); i++)
		{
			const auto *def = definitions->PdefAt(i);
			const BOOL match = Definitions::EMatch == def->Binding();
			BOOL inputsReady = true;
			for (ULONG operand = 0; operand < def->Arity(); operand++)
			{
				const CDSLSymbol *input = def->PsymOperand(operand);
				if (match && available.count(def->PsymOutput()))
					available.insert(input);
				inputsReady &= 0 != available.count(input);
			}
			if (!match && inputsReady)
				available.insert(def->PsymOutput());
		}
	} while (previous != available.size());
	if (!deferredChecks.empty())
	{
		// The checker sees the whole target tree for these legacy observations;
		// target metadata is therefore not required to be an alias.
		for (ULONG i = 0; i < target->Pdrgpsym()->Size(); i++)
			available.insert((*target->Pdrgpsym())[i]);
	}
	// A constructive predicate must affect the target tree.  This keeps an
	// intermediate PredicateAnd legal only when a target predicate consumes it;
	// otherwise the rule contains a disconnected, non-semantic binding.
	for (const CDSLConstraint *con : columnChecks)
	{
		if (EdslconPredicateAnd != con->Edslcon())
		{
			continue;
		}
		const CDSLSymbol *output = (*con->Pdrgpsym())[0];
		BOOL reachable = FOpContainsSymbol(target->PopRoot(), output);
		for (ULONG i = 0; !reachable &&
				i < target->PopRoot()->Pdrgpsym()->Size(); i++)
		{
			reachable = definitions->FUses(
				(*target->PopRoot()->Pdrgpsym())[i], output);
		}
		if (!reachable)
		{
			bctx.Fail("constructive predicate is disconnected from target tree");
			return false;
		}
	}
	for (const CDSLConstraint *con : deferredChecks)
	{
		for (ULONG slot = 0; slot < con->Pdrgpsym()->Size(); slot++)
			if (EdslsideSource == (*con->Pdrgpsym())[slot]->Eside() &&
				!available.count((*con->Pdrgpsym())[slot]))
			{
				bctx.Fail("semantic constraint depends on an unbound source capture");
				return false;
			}
	}
	for (ULONG i = 0; i < constraints->Size(); i++)
	{
		const auto *con = (*constraints)[i];
		if (!FBindingProperty(con->Edslcon()))
			continue;
		for (ULONG slot = 0; slot < con->Pdrgpsym()->Size(); slot++)
		{
			if (!available.count((*con->Pdrgpsym())[slot]))
			{
				bctx.Fail("property check depends on an unbound expression or metadata");
				return false;
			}
		}
	}
	for (const CDSLFragment *fragment : {source, target})
	{
		for (ULONG i = 0; i < fragment->Pdrgpsym()->Size(); i++)
		{
			if (!available.count((*fragment->Pdrgpsym())[i]))
			{
				bctx.Fail(
					"unreachable source pattern or undefined expression input/target");
				return false;
			}
		}
	}
	return true;
}
}  // namespace gpopt::dslparser
