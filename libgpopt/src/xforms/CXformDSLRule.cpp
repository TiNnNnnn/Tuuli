#include "gpopt/xforms/CXformDSLRule.h"

#include "gpos/common/CAutoRef.h"

#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/operators/CExpressionHandle.h"
#include "gpopt/operators/CLogicalLimit.h"
#include "gpopt/operators/CPatternTree.h"
#include "naucrates/traceflags/traceflags.h"

using namespace gpopt;

CExpression *
CXformDSLRule::PexprWithTreeChildren(CMemoryPool *mp, COperator *root,
									ULONG arity)
{
	CAutoRef<CExpressionArray> children(GPOS_NEW(mp) CExpressionArray(mp));
	for (ULONG i = 0; i < arity; ++i)
	{
		children->Append(GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CPatternTree(mp)));
	}
	return GPOS_NEW(mp) CExpression(mp, root, children.Reset());
}

CXform::EXformPromise
CXformDSLRule::Exfp(CExpressionHandle &handle) const
{
	if (!GPOS_FTRACE(EopttracePreserveOpsForDSL))
	{
		return ExfpNone;
	}
	auto *engine = CDSLRuleEngine::Instance();
	if (nullptr == engine)
	{
		return ExfpNone;
	}

	auto root = PexprPattern()->Pop()->Eopid();
	switch (root)
	{
		case COperator::EopPatternTree:
			// The aggregate pattern binds the whole tree for both aggregate roots.
			root = handle.Pop()->Eopid();
			if (COperator::EopLogicalGbAgg != root &&
				COperator::EopLogicalGbAggDeduplicate != root)
			{
				return ExfpNone;
			}
			break;
		case COperator::EopPatternNode:
			root = handle.Pop()->Eopid();
			break;
		case COperator::EopLogicalLimit:
		{
			auto *limit = CLogicalLimit::PopConvert(handle.Pop());
			if (!limit->FGlobal() || limit->IsTopLimitUnderDMLorCTAS())
			{
				return ExfpNone;
			}
			break;
		}
		case COperator::EopLogicalMaxOneRow:
		case COperator::EopLogicalSequenceProject:
			return engine->FHasEnabledCBORuleForRoot(root) ? ExfpHigh : ExfpNone;
		default:
			break;
	}
	return 0 < engine->PdrgpruleForRoot(root)->Size() ? ExfpHigh : ExfpNone;
}

void
CXformDSLRule::Transform(CXformContext *context, CXformResult *result,
						 CExpression *expr) const
{
	GPOS_ASSERT(nullptr != context);
	GPOS_ASSERT(FPromising(context->Pmp(), this, expr));
	GPOS_ASSERT(FCheckPattern(expr));

	CMemoryPool *mp = context->Pmp();
	auto *engine = CDSLRuleEngine::Instance();
	GPOS_ASSERT(nullptr != engine);
	const auto root = expr->Pop()->Eopid();
	CAutoRef<CDSLRuleArray> rules(engine->PdrgpruleCandidates(mp, root, expr));
	const BOOL nativeUnnest = COperator::EopLogicalSelect == root &&
							  GPOPT_FENABLED_XFORM(CXform::ExfSelect2Apply);
	for (ULONG i = 0; i < rules->Size(); ++i)
	{
		const CDSLRule *rule = (*rules)[i];
		// Defer untyped subqueries to Apply when native unnesting is on.
		// Typed bindings need the original scalar expression in Select.
		if (nativeUnnest && !rule->FUsesTypedBindings() &&
			CDSLOpKindTable::FHasPreUnnestRepresentation(
				rule->PfragSrc()->PopRoot()->Edslop()))
		{
			continue;
		}
		CExpression *alternative = nullptr;
		if (CExpression *target = engine->PexprApply(mp, rule, expr, &alternative))
		{
			result->Add(target);
			if (alternative) result->Add(alternative);
		}
	}
}
