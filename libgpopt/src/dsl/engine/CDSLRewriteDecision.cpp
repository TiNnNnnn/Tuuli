//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRewriteDecision.cpp
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRewriteDecision.h"

using namespace gpopt;

CDSLRewriteDecision::CDSLRewriteDecision(
	CDSLModel *pmodel, EDslRewriteDecisionStatus status, SDetails &&details,
	CExpression *target, CDSLPendingCTEs *pending)
	: m_status(status),
	  m_pmodel(pmodel),
	  m_pexprTarget(target),
	  m_details(std::move(details))
{
	if (pending)
	{
		m_pending_ctes.ids.swap(pending->ids);
	}
	GPOS_ASSERT(nullptr != pmodel);
	GPOS_ASSERT((EdsldecisionReady == status || EdsldecisionDuplicate == status) ==
				(nullptr != target));
}

CDSLRewriteDecision::~CDSLRewriteDecision()
{
	CRefCount::SafeRelease(m_pexprTarget);
	CRefCount::SafeRelease(m_pmodel);
}

CExpression *
CDSLRewriteDecision::PexprDetachTarget()
{
	PublishSharedInputs();
	CExpression *target = m_pexprTarget;
	m_pexprTarget = nullptr;
	return target;
}
