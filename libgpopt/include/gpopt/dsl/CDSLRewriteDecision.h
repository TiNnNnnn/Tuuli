// One binding's evaluation. Only its scheduler can publish the target and CTEs.
#ifndef GPOPT_CDSLRewriteDecision_H
#define GPOPT_CDSLRewriteDecision_H

#include <string>
#include <utility>
#include "gpos/base.h"

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLProvenance.h"
#include "gpopt/dsl/CDSLPendingCTEs.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

enum EDslRewriteDecisionStatus
{
	EdsldecisionMatchRejected,
	EdsldecisionConstraintRejected,
	EdsldecisionInstantiateRejected,
	EdsldecisionDuplicate,
	EdsldecisionReady
};

class CDSLRewriteDecision
{
public:
	struct SDetails
	{
		const CDSLConstraint *failedConstraint = nullptr;
		ULONG failedIndex = gpos::ulong_max;
		ULONG matchUs = 0;
		ULONG constraintUs = 0;
		ULONG instantiateUs = 0;
		ULONG sourceFingerprint = 0;
		ULONG targetFingerprint = 0;
		CDSLTargetInputOriginArray inputOrigins;
		std::string inputContext;
	};

private:
	EDslRewriteDecisionStatus m_status;
	CDSLModel *m_pmodel;
	CExpression *m_pexprTarget;
	SDetails m_details;
	CDSLPendingCTEs m_pending_ctes;

public:
	CDSLRewriteDecision(const CDSLRewriteDecision &) = delete;

	CDSLRewriteDecision(CDSLModel *pmodel, EDslRewriteDecisionStatus status,
						SDetails &&details, CExpression *target = nullptr,
						CDSLPendingCTEs *pending = nullptr);
	~CDSLRewriteDecision();

	EDslRewriteDecisionStatus Status() const { return m_status; }
	CDSLModel *Pmodel() const { return m_pmodel; }
	CExpression *PexprTarget() const { return m_pexprTarget; }
	const CDSLConstraint *PconFailed() const { return m_details.failedConstraint; }
	ULONG UlFailedConstraint() const { return m_details.failedIndex; }
	ULONG UlMatchUs() const { return m_details.matchUs; }
	ULONG UlConstraintUs() const { return m_details.constraintUs; }
	ULONG UlInstantiateUs() const { return m_details.instantiateUs; }
	ULONG UlSourceFingerprint() const { return m_details.sourceFingerprint; }
	ULONG UlTargetFingerprint() const { return m_details.targetFingerprint; }
	const std::string &InputContext() const { return m_details.inputContext; }
	const CDSLTargetInputOriginArray &
	TargetInputOrigins() const
	{
		return m_details.inputOrigins;
	}

	void PublishSharedInputs() { m_pending_ctes.ids.clear(); }

	// Publish the target and transfer its reference to the scheduler.
	CExpression *PexprDetachTarget(BOOL statsOnly = false);

	// Transfer the binding model when a representation adapter rebuilds the
	// scheduler-neutral decision around an equivalent source view.
};
}  // namespace gpopt

#endif  // !GPOPT_CDSLRewriteDecision_H
