// Source occurrences, fresh range variables and candidate-local CTE ownership.
#include "gpopt/dsl/CDSLInstantiator.h"
#include "gpopt/dsl/CDSLColumnDomain.h"

#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/xforms/CXformUtils.h"

using namespace gpopt;

CDSLPendingCTEs::~CDSLPendingCTEs()
{
	for (auto it = ids.rbegin(); it != ids.rend(); ++it)
	{
		if (*it != gpos::ulong_max)
		{
			COptCtxt::PoctxtFromTLS()->Pcteinfo()->DiscardUnpublishedProducer(*it);
		}
	}
}

CDSLInstantiator::~CDSLInstantiator()
{
	for (auto &entry : m_input_col_maps)
	{
		entry.second->Release();
	}
}

BOOL
CDSLInstantiator::FPrepareSharedInputs(const CDSLRule *prule,
									   const CDSLModel *pmodel)
{
	if (prule->PconInvalidSharedInput()) return false;
	for (const auto *source : prule->SharedSources())
	{
		CExpression *input = pmodel->PexprTable(source);
		// A global producer cannot see outer parameters. Inlining may evaluate
		// each consumer separately, so they must then produce the same bag.
		if (nullptr == input || 0 != input->DeriveOuterReferences()->Size() ||
			(COptCtxt::PoctxtFromTLS()->Pcteinfo()->FEnableInlining() &&
			 !dslproperties::FQueryDemandInsensitive(input)))
			return false;
	}
	m_shared_ctes.ids.resize(prule->SharedSources().size(), gpos::ulong_max);
	return true;
}

CExpression *
CDSLInstantiator::PexprFinalizeSharedInputs(CExpression *pexpr) const
{
	GPOS_ASSERT(pexpr);
	for (ULONG ul = m_shared_ctes.ids.size(); 0 < ul; ul--)
	{
		const ULONG id = m_shared_ctes.ids[ul - 1];
		if (id == gpos::ulong_max)
		{
			pexpr->Release();
			return nullptr;
		}
		pexpr = GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalCTEAnchor(m_mp, id), pexpr);
	}
	return pexpr;
}

// Only the copied column names are shared. Nested remapping stays local
// because different bindings can expose different child expressions.
CColRef *
CDSLInstantiator::PcrCopyOutput(const CDSLOp *slot, CColRef *column,
								UlongToColRefMap *mapping) const
{
	const ULONG id = column->Id();
	if (auto *existing = mapping->Find(&id)) return existing;
	auto *ctx = COptCtxt::PoctxtFromTLS();
	auto create = [&]() { return ctx->Pcf()->PcrCopy(column); };
	auto *copy = m_origin ? ctx->PcrDSLColumn(m_origin, slot, id, create) : create();
	mapping->InsertUnique(GPOS_NEW(m_mp) ULONG(id), copy);
	return copy;
}

CColRefArray *
CDSLInstantiator::PdrgpcrCopyOutputs(const CDSLOp *slot, CColRefArray *cols,
									UlongToColRefMap *mapping) const
{
	auto *copies = GPOS_NEW(m_mp) CColRefArray(m_mp, cols->Size());
	for (ULONG i = 0; i < cols->Size(); ++i)
		copies->Append(PcrCopyOutput(slot, (*cols)[i], mapping));
	return copies;
}

// Most templates read one or two sources. Wider joins retain the same
// pointer identity and lookup semantics in the overflow set.
BOOL
CDSLInstantiator::FFirstOccurrence(const CDSLSymbol *source) const
{
	for (auto &seen : m_first_inputs)
	{
		if (seen == source) return false;
		if (!seen)
		{
			seen = source;
			return true;
		}
	}
	return m_other_inputs.insert(source).second;
}

CExpression *
CDSLInstantiator::PexprBuildInput(const CDSLOp *pop,
								  const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
	if (nullptr == pdrgpsym || 1 != pdrgpsym->Size())
	{
		return nullptr;
	}
	const CDSLSymbol *psymTarget = (*pdrgpsym)[0];
	const CDSLSymbol *psymTable = PsymResolve(psymTarget);
	CExpression *pexpr = pmodel->PexprTable(psymTable);
	if (nullptr == pexpr)
	{
		return nullptr;
	}
	UlongToColRefMap *mapping = nullptr;
	if (!FFirstOccurrence(psymTable))
	{
		CAutoRef<UlongToColRefMap> owned(GPOS_NEW(m_mp) UlongToColRefMap(m_mp));
		if (!m_input_col_maps.emplace(pop, owned.Value()).second) return nullptr;
		mapping = owned.Reset();
	}
	const ULONG slot = m_prule->UlSharedSlot(psymTarget);
	if (slot != gpos::ulong_max)
	{
		// A shared producer and every reader must expose the same row as OutputAttrs.
		CAutoRef<CColRefArray> output(CDSLColumnDomain::PdrgpcrOutput(m_mp, pexpr->DeriveOutputColumns()));
		ULONG &id = m_shared_ctes.ids[slot];
		if (id == gpos::ulong_max)
		{
			// Preprocessing the next producer marks CTEs with no consumers unused.
			id = COptCtxt::PoctxtFromTLS()->Pcteinfo()->next_id();
			(void) CXformUtils::PexprAddCTEProducer(m_mp, id, output.Value(), pexpr);
		}
		if (!mapping) return CXformUtils::PexprCTEConsumer(m_mp, id, output.Reset());
		auto *copy = CUtils::PdrgpcrCopy(m_mp, output.Value(), false, mapping);
		return CXformUtils::PexprCTEConsumer(m_mp, id, copy);
	}
	if (!mapping)
	{
		pexpr->AddRef();
		return pexpr;
	}

	// A repeated target occurrence denotes another range variable. Reusing the
	// same CColRefs would conflate both occurrences and, inside a SetOp, violate
	// the per-input column identity contract. Copy the complete subtree using a
	// fresh output-column map, as native ORCA distribution xforms do.
	const CColRefSet *outerRefs = pexpr->DeriveOuterReferences();
	if (!pexpr->DeriveOutputColumns()->IsDisjoint(outerRefs))
		return nullptr;  // One mapping cannot both rename and preserve the same column.
	CColRefSetIter output(*pexpr->DeriveOutputColumns());
	while (output.Advance()) PcrCopyOutput(pop, output.Pcr(), mapping);
	// Range-local columns are fresh. References to an enclosing query keep its identity.
	CColRefSetIter outer(*outerRefs);
	while (outer.Advance())
	{
		CColRef *col = outer.Pcr();
		mapping->Insert(GPOS_NEW(m_mp) ULONG(col->Id()), col);
	}
	return pexpr->PexprCopyWithRemappedColumns(m_mp, mapping, true /*must_exist*/);
}

CExpression *
CDSLInstantiator::PexprBuildEmpty(const CDSLOp *pop,
								  const CDSLModel *pmodel) const
{
	CDSLSymbolArray *pdrgpsym = pop->Pdrgpsym();
	if (nullptr == pdrgpsym || 1 != pdrgpsym->Size())
	{
		return nullptr;
	}
	const CDSLSymbol *psymTable = PsymResolve((*pdrgpsym)[0]);
	CExpression *pexprSchemaSource = pmodel->PexprTable(psymTable);
	if (nullptr == pexprSchemaSource)
	{
		return nullptr;
	}
	CColRefArray *pdrgpcrOutput =
		pexprSchemaSource->DeriveOutputColumns()->Pdrgpcr(m_mp);
	return GPOS_NEW(m_mp) CExpression(
		m_mp,
		GPOS_NEW(m_mp) CLogicalConstTableGet(
			m_mp, pdrgpcrOutput, GPOS_NEW(m_mp) IDatum2dArray(m_mp)));
}
