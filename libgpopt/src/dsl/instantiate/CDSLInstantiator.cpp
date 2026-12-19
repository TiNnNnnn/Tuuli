// Dispatch a target, retain its input origins and return a Memo-ready root.
#include "gpopt/dsl/CDSLInstantiator.h"
#include "../CDSLExpressionTree.h"

#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CPredicateUtils.h"

using namespace gpopt;

CDSLInstantiator::CDSLInstantiator(CMemoryPool *mp, const CGroupExpression *origin)
	: m_mp(mp),
	  m_origin(origin),
	  m_prule(nullptr),
	  m_pinput_origins(nullptr)
{
	GPOS_ASSERT(nullptr != mp);
}

void
CDSLInstantiator::IndexTargetInputs(const CDSLOp *pop,
									 const std::string &path)
{
	if (EdslopInput == pop->Edslop())
	{
		m_target_input_paths.emplace(pop, path);
		return;
	}
	for (ULONG child = 0; child < pop->UlChildren(); ++child)
	{
		IndexTargetInputs((*pop)[child],
						  path + "/" + std::to_string(child));
	}
}

void
CDSLInstantiator::RecordBuiltInput(const CDSLOp *pop,
								const CExpression *pexpr) const
{
	if (nullptr == m_pinput_origins || nullptr == pexpr)
	{
		return;
	}
	auto path = m_target_input_paths.find(pop);
	if (m_target_input_paths.end() != path)
	{
		m_built_input_roots.emplace_back(pexpr, path->second);
	}
}

BOOL
CDSLInstantiator::FFindExpressionPath(const CExpression *root,
								   const CExpression *target,
								   std::string *path) const
{
	if (root == target)
	{
		return true;
	}
	for (ULONG child = 0; child < root->Arity(); ++child)
	{
		const size_t length = path->size();
		path->append("/").append(std::to_string(child));
		if (FFindExpressionPath((*root)[child], target, path))
		{
			return true;
		}
		path->resize(length);
	}
	return false;
}

void
CDSLInstantiator::CollectTargetInputOrigins(const CExpression *root)
{
	if (nullptr == m_pinput_origins || nullptr == root)
	{
		return;
	}
	for (const auto &input : m_built_input_roots)
	{
		std::string expressionPath("r");
		if (FFindExpressionPath(root, input.first, &expressionPath))
		{
			m_pinput_origins->push_back({input.second, expressionPath});
		}
	}
}

CExpression *
CDSLInstantiator::PexprBuild(const CDSLOp *pop, const CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != pop);

	switch (pop->Edslop())
	{
		case EdslopInput:
		{
			auto *input = PexprBuildInput(pop, pmodel);
			RecordBuiltInput(pop, input);
			return input;
		}
		case EdslopEmpty:
			return PexprBuildEmpty(pop, pmodel);
		case EdslopFilter:
			return PexprBuildFilter(pop, pmodel);
		case EdslopProj:
			return PexprBuildProj(pop, pmodel);
		case EdslopProjectSet:
		case EdslopCompute:
			return PexprBuildCompute(pop, pmodel);
		case EdslopBind:
			return PexprBuildBind(pop, pmodel);
		case EdslopAgg:
			return PexprBuildAgg(pop, pmodel);
		case EdslopExists:
		case EdslopNotExists:
			return PexprBuildExists(pop, pmodel);
		case EdslopInSubFilter:
			return PexprBuildInSub(pop, pmodel);
		case EdslopAny:
		case EdslopAll:
			return PexprBuildQuantified(pop, pmodel);
		case EdslopUnion:
		case EdslopIntersect:
		case EdslopExcept:
			return PexprBuildUnion(pop, pmodel);
		case EdslopSort:
			return PexprBuildSort(pop, pmodel);
		case EdslopLimit:
			return PexprBuildLimit(pop, pmodel);
		case EdslopWindowRows:
		case EdslopWindowFrame:
			return PexprBuildWindow(pop, pmodel);
		case EdslopRowNumber:
			return PexprBuildRowNumber(pop, pmodel);
		case EdslopAssertMaxOneRow:
			return PexprBuildAssertMaxOneRow(pop, pmodel);
		case EdslopMaxOneRow:
			// MaxOneRow is an input/source contract. Targets use its executable
			// AssertMaxOneRow representation so no logical placeholder survives.
			return nullptr;
		case EdslopInnerJoin:
		case EdslopLeftJoin:
		case EdslopFullJoin:
		case EdslopSemiJoin:
		case EdslopSemiApply:
		case EdslopAntiJoin:
		case EdslopAntiApply:
		case EdslopAntiJoinNotIn:
		case EdslopAntiApplyNotIn:
		case EdslopInnerApply:
		case EdslopLeftOuterApply:
			return PexprBuildJoin(pop, pmodel);
		default:
			return nullptr;
	}
}

CExpression *
CDSLInstantiator::PexprInstantiate(const CDSLRule *prule,
								   const CDSLModel *pmodel,
								   CDSLTargetInputOriginArray *inputOrigins,
								   CDSLPendingCTEs *pending)
{
	GPOS_ASSERT(nullptr != prule);
	GPOS_ASSERT(nullptr != pmodel);

	m_prule = prule;
	m_pinput_origins = inputOrigins;
	if (nullptr != m_pinput_origins)
	{
		m_pinput_origins->clear();
		IndexTargetInputs(prule->PfragTgt()->PopRoot(), "r");
	}
	if (!FPrepareSharedInputs(prule, pmodel))
	{
		return nullptr;
	}
	const auto *source = prule->PfragSrc()->PopRoot();
	const auto *target = prule->PfragTgt()->PopRoot();
	auto *dqa = pmodel->PexprDistinctAgg();
	CExpression *result = dqa ? PexprDropAggregateDistinct(dqa) : PexprBuild(target, pmodel);
	if (!result) return nullptr;

	// Dropping a redundant GbAgg or CTE anchor keeps the child's columns.
	// A trivial Select avoids replacing a Memo group directly with its child.
	const BOOL dropDedup = pmodel->FDedupDrop() && source->Edslop() == EdslopProj &&
		source->FDistinct() && !(target->Edslop() == EdslopProj && target->FDistinct());
	const BOOL dropAnchor = source->Edslop() == EdslopCTEAnchor && target->Edslop() == EdslopInput;
	if (dropDedup || dropAnchor)
		result = GPOS_NEW(m_mp) CExpression(m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp),
			result, CPredicateUtils::PexprConjunction(m_mp, nullptr));

	result = PexprFinalizeSharedInputs(result);
	if (!result) return nullptr;
	CollectTargetInputOrigins(result);
	if (result->Pgexpr())
	{
		// Only the root must be fresh. Re-inserting descendants can create
		// cyclic Memo dependencies when equivalent groups are merged.
		result->Pop()->AddRef();
		auto *fresh = dsltree::PexprWithOperator(m_mp, result, result->Pop());
		result->Release();
		result = fresh;
	}
	if (pending)
	{
		GPOS_ASSERT(pending->ids.empty());
		pending->ids.swap(m_shared_ctes.ids);
	}
	else
		m_shared_ctes.ids.clear();
	return result;
}
