#include "CDSLBindingSignatures.h"

#include <cstring>
#include <iterator>

using namespace gpopt;

namespace
{
constexpr CDSLBindingSignatures::SBindingSignature binding_signatures[] = {
	{EdslexprContext, "Context", 1, {EdslsymScalar, EdslsymScalar}},
	{EdslexprContext, "Context", 2, {EdslsymScalar, EdslsymScalar, EdslsymScalar}},
	{EdslexprContext, "Context", 1, {EdslsymPred, EdslsymScalar}},
	{EdslexprContext, "Context", 2, {EdslsymPred, EdslsymPred, EdslsymScalar}},
	{EdslexprContext, "Context", 1, {EdslsymExpr, EdslsymScalar}},
	{EdslexprContext, "Context", 2, {EdslsymExpr, EdslsymExpr, EdslsymScalar}},
	{EdslexprContext, "Context", 1, {EdslsymWindow, EdslsymScalar}},
	{EdslexprContext, "Context", 2, {EdslsymWindow, EdslsymWindow, EdslsymScalar}},
	{EdslexprContext, "Context", 1, {EdslsymFunc, EdslsymScalar}},
	{EdslexprContext, "Context", 2, {EdslsymFunc, EdslsymFunc, EdslsymScalar}},
	{EdslexprAnd, "And", 2, {EdslsymPred, EdslsymPred, EdslsymPred}},
	{EdslexprOr, "Or", 2, {EdslsymPred, EdslsymPred, EdslsymPred}},
	{EdslexprNullSafeEq, "NullSafeEq", 2, {EdslsymPred, EdslsymAttrs, EdslsymAttrs}},
	{EdslexprItem, "Item", 0, {EdslsymExpr}},
	{EdslexprConcat, "ExprConcat", 2, {EdslsymExpr, EdslsymExpr, EdslsymExpr}},
	{EdslexprNulls, "ExprNulls", 1, {EdslsymExpr, EdslsymAttrs}},
	{EdslexprItem, "Item", 3, {EdslsymExpr, EdslsymScalar, EdslsymAttrs, EdslsymExpr}},
	{EdslexprBoolValue, "BoolValue", 1, {EdslsymScalar, EdslsymPred}},
	{EdslexprCase, "Case", 3, {EdslsymScalar, EdslsymPred, EdslsymScalar, EdslsymScalar}},
	{EdslexprValueBool, "ValueBool", 1, {EdslsymPred, EdslsymScalar}},
	{EdslexprCall, "Call", 2, {EdslsymScalar, EdslsymCallHead, EdslsymValueList}},
	{EdslexprScalarSubquery, "Subquery", 2, {EdslsymScalar, EdslsymAttrs, EdslsymTable}},
	{EdslexprArgs, "Args", 0, {EdslsymValueList}},
	{EdslexprArgs, "Args", 2, {EdslsymValueList, EdslsymScalar, EdslsymValueList}},
	{EdslexprColumn, "Column", 1, {EdslsymScalar, EdslsymAttrs}},
	{EdslexprScalarDeps, "ScalarDeps", 1, {EdslsymAttrs, EdslsymScalar}},
	{EdslexprScalarDeps, "ScalarDeps", 1, {EdslsymAttrs, EdslsymExpr}},
	{EdslexprScalarDeps, "ScalarDeps", 1, {EdslsymAttrs, EdslsymPred}},
	{EdslexprScalarDeps, "ScalarDeps", 1, {EdslsymAttrs, EdslsymFunc}},
	{EdslexprExists, "Exists", 1, {EdslsymPred, EdslsymTable}},
	{EdslexprAny, "Any", 4, {EdslsymPred, EdslsymCompareHead, EdslsymValueList, EdslsymAttrs, EdslsymTable}},
	{EdslexprAll, "All", 4, {EdslsymPred, EdslsymCompareHead, EdslsymValueList, EdslsymAttrs, EdslsymTable}},
	{EdslexprCompare, "Compare", 2, {EdslsymPred, EdslsymCompareHead, EdslsymValueList}},
	{EdslexprNotTrue, "NotTrue", 1, {EdslsymPred, EdslsymPred}},
	{EdslexprNot, "Not", 1, {EdslsymPred, EdslsymPred}},
};
static_assert([] {
	for (const auto &signature : binding_signatures)
		if (signature.arity >= std::size(signature.types)) return false;
	return true;
}(), "Binding signatures include one result before the operands");
}  // namespace

const CDSLBindingSignatures::SBindingSignature *
CDSLBindingSignatures::Signatures(std::size_t &count)
{
	count = std::size(binding_signatures);
	return binding_signatures;
}

const CDSLBindingSignatures::SBindingSignature *
CDSLBindingSignatures::PsigBinding(const char *name, std::uint32_t arity,
	const std::vector<EDslSymbolKind> &types)
{
	if (!types.empty() && types.size() != arity + 1) return nullptr;
	const SBindingSignature *result = nullptr;
	for (const auto &signature : binding_signatures)
	{
		if (signature.arity == arity && nullptr != name &&
			0 == std::strcmp(signature.name, name))
		{
			bool matches = true;
			for (std::uint32_t i = 0; i < types.size(); ++i)
				matches &= EdslsymSentinel == types[i] || types[i] == signature.types[i];
			if (!matches) continue;
			if (nullptr != result) return nullptr;  // Ambiguous; never choose by declaration order.
			result = &signature;
		}
	}
	return result;
}

const CDSLBindingSignatures::SBindingSignature *
CDSLBindingSignatures::PsigBinding(EDslExpressionKind kind, std::uint32_t arity,
	const std::vector<EDslSymbolKind> &types)
{
	return PsigBinding(SzBindingName(kind), arity, types);
}

const char *
CDSLBindingSignatures::SzBindingName(EDslExpressionKind kind)
{
	for (const auto &signature : binding_signatures)
	{
		if (signature.kind == kind)
		{
			return signature.name;
		}
	}
	return EdslexprRef == kind ? "Ref" : nullptr;
}
