//---------------------------------------------------------------------------
// MONSOON DSL rule engine — CDSLInstantiator.cpp
// Lifecycle, shared inputs, target dispatch and Memo root/provenance contracts.
//---------------------------------------------------------------------------
#include "gpopt/dsl/ir/CDSLOpTraversal.h"
#include "gpopt/dsl/CDSLInstantiator.h"
#include "CDSLInstantiatorUtils.h"

#include "gpopt/base/CColRefSetIter.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/dsl/CDSLExpressionProperties.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalConstTableGet.h"
#include "gpopt/operators/CLogicalCTEAnchor.h"
#include "gpopt/operators/CLogicalSelect.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/operators/CScalarAggFunc.h"
#include "gpopt/operators/CScalarProjectList.h"
#include "gpopt/operators/CScalarValuesList.h"
#include "gpopt/xforms/CXformUtils.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{
BOOL
FContainsInputSymbol(const CDSLOp *pop, const CDSLSymbol *psym)
{
	return dslir::FAnyOp(pop, [psym](const CDSLOp &node) {
		const auto *ports = node.Pdrgpsym();
		return EdslopInput == node.Edslop() && nullptr != ports &&
			1 == ports->Size() && (*ports)[0] == psym;
	});
}

// Rebuild a matched GbAgg while removing only aggregate DISTINCT semantics.
// The relational child, grouping metadata, output columns, ordinary/direct
// arguments and ORDER BY metadata are preserved; the DISTINCT flag and its
// sort-group metadata are cleared on freshly built aggregate operators.
CExpression *
PexprWithoutDistinctAgg(CMemoryPool *mp, CExpression *pexprAgg)
{
	GPOS_ASSERT(COperator::EopLogicalGbAgg == pexprAgg->Pop()->Eopid());
	CLogicalGbAgg *popGbAgg = CLogicalGbAgg::PopConvert(pexprAgg->Pop());
	// Removing aggregate DISTINCT can change the order of aggregate inputs.
	// A non-null grouping key makes every group a singleton even when an
	// argument is computed, or the aggregate is order-sensitive.
	const BOOL singleton = dslproperties::FGroupingIdentifiesInputRow(
		mp, (*pexprAgg)[0], popGbAgg->Pdrgpcr());
	if (!singleton)
		return nullptr;

	CExpression *pexprOldList = (*pexprAgg)[1];
	CExpressionArray *pdrgpexprNewElems =
		GPOS_NEW(mp) CExpressionArray(mp);

	for (ULONG ul = 0; ul < pexprOldList->Arity(); ul++)
	{
		CExpression *pexprOldElem = (*pexprOldList)[ul];
		CExpression *pexprOldFunc = (*pexprOldElem)[0];
		CScalarAggFunc *popOldFunc =
			CScalarAggFunc::PopConvert(pexprOldFunc->Pop());
		if (!popOldFunc->IsDistinct())
		{
			pexprOldElem->AddRef();
			pdrgpexprNewElems->Append(pexprOldElem);
			continue;
		}

		popOldFunc->MDId()->AddRef();
		popOldFunc->GetArgTypes()->AddRef();
		IMDId *pmdidResolved = nullptr;
		if (popOldFunc->FHasAmbiguousReturnType())
		{
			pmdidResolved = popOldFunc->MdidType();
			pmdidResolved->AddRef();
		}
		CScalarAggFunc *popNewFunc = CUtils::PopAggFunc(
			mp, popOldFunc->MDId(),
			GPOS_NEW(mp)
				CWStringConst(mp, popOldFunc->PstrAggFunc()->GetBuffer()),
			false /*is_distinct*/, popOldFunc->Eaggfuncstage(),
			popOldFunc->FSplit(), pmdidResolved, popOldFunc->AggKind(),
			popOldFunc->GetArgTypes(), popOldFunc->FRepSafe(),
			popOldFunc->IsAggStar());
		CExpressionArray *pdrgpexprArgs = GPOS_NEW(mp) CExpressionArray(mp);
		for (ULONG ulArg = 0; ulArg < pexprOldFunc->Arity(); ulArg++)
		{
			if (EaggfuncIndexDistinct == ulArg)
			{
				pdrgpexprArgs->Append(GPOS_NEW(mp) CExpression(
					mp, GPOS_NEW(mp) CScalarValuesList(mp),
					GPOS_NEW(mp) CExpressionArray(mp)));
				continue;
			}
			CExpression *pexprArg = (*pexprOldFunc)[ulArg];
			pexprArg->AddRef();
			pdrgpexprArgs->Append(pexprArg);
		}
		CExpression *pexprNewFunc =
			GPOS_NEW(mp) CExpression(mp, popNewFunc, pdrgpexprArgs);
		pexprOldElem->Pop()->AddRef();
		pdrgpexprNewElems->Append(GPOS_NEW(mp) CExpression(
			mp, pexprOldElem->Pop(), pexprNewFunc));
	}

	CExpression *pexprNewList = GPOS_NEW(mp) CExpression(
		mp, GPOS_NEW(mp) CScalarProjectList(mp), pdrgpexprNewElems);
	// The adapter only matches the original user-level global aggregate. Keep
	// its constructor form and stage: passing a null minimal-group array to the
	// split-aggregate overload would silently turn it into the full group set.
	GPOS_ASSERT(nullptr == popGbAgg->PdrgpcrMinimal());
	popGbAgg->Pdrgpcr()->AddRef();
	CColRefArray *pdrgpcrArgDQA = popGbAgg->PdrgpcrArgDQA();
	if (nullptr != pdrgpcrArgDQA)
	{
		pdrgpcrArgDQA->AddRef();
	}
	CLogicalGbAgg *popNewAgg = GPOS_NEW(mp) CLogicalGbAgg(
		mp, popGbAgg->Pdrgpcr(), popGbAgg->Egbaggtype(),
		popGbAgg->FGeneratesDuplicates(), pdrgpcrArgDQA,
		popGbAgg->AggStage());
	(*pexprAgg)[0]->AddRef();
	return GPOS_NEW(mp) CExpression(mp, popNewAgg, (*pexprAgg)[0],
									pexprNewList);
}
}  // namespace

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::CDSLInstantiator
//---------------------------------------------------------------------------
CDSLInstantiator::CDSLInstantiator(CMemoryPool *mp, const CGroupExpression *origin)
	: m_mp(mp),
	  m_origin(origin),
	  m_phmAlias(nullptr),
	  m_phmDerivedCols(nullptr),
	  m_phmDerivedPreds(nullptr),
	  m_prule(nullptr),
	  m_pdrgpsymBuiltInputs(nullptr),
	  m_pinput_origins(nullptr)
{
	GPOS_ASSERT(nullptr != mp);
	m_phmAlias = GPOS_NEW(mp) CDSLSymbolAliasMap(mp);
	m_phmDerivedCols = GPOS_NEW(mp) CDSLSymbolToRefMap(mp);
	m_phmDerivedPreds = GPOS_NEW(mp) CDSLSymbolToExpressionMap(mp);
	m_pdrgpsymBuiltInputs = GPOS_NEW(mp) CDSLSymbolArray(mp);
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

//---------------------------------------------------------------------------
//	@function:
//		CDSLPendingCTEs::~CDSLPendingCTEs
//---------------------------------------------------------------------------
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
	m_pdrgpsymBuiltInputs->Release();
	m_phmDerivedPreds->Release();
	m_phmDerivedCols->Release();
	m_phmAlias->Release();
}

BOOL
CDSLInstantiator::FPrepareSharedInputs(const CDSLRule *prule,
									   const CDSLModel *pmodel)
{
	std::unordered_map<const CDSLSymbol *, ULONG> indexBySource;
	for (ULONG ul = 0; ul < prule->Pdrgpcon()->Size(); ul++)
	{
		const CDSLConstraint *pcon = (*prule->Pdrgpcon())[ul];
		if (EdslconTableShared != pcon->Edslcon())
		{
			continue;
		}
		const CDSLSymbol *targets[] = {
			(*pcon->Pdrgpsym())[0], (*pcon->Pdrgpsym())[1]};
		const CDSLSymbol *source = PsymResolve(targets[0]);
		if (source != PsymResolve(targets[1]) || EdslsideSource != source->Eside())
			return false;
		CExpression *input = pmodel->PexprTable(source);
		// A global producer cannot see outer parameters. Inlining may evaluate
		// each consumer separately, so they must then produce the same bag.
		if (nullptr == input || 0 != input->DeriveOuterReferences()->Size() ||
			(COptCtxt::PoctxtFromTLS()->Pcteinfo()->FEnableInlining() &&
			 !dslproperties::FQueryDemandInsensitive(input)))
			return false;
		for (const CDSLSymbol *target : targets)
		{
			if (!FContainsInputSymbol(prule->PfragTgt()->PopRoot(), target))
			{
				return false;
			}
		}

		auto sourceIndex = indexBySource.emplace(source, m_shared_ctes.ids.size());
		if (sourceIndex.second)
		{
			m_shared_ctes.ids.push_back(gpos::ulong_max);
		}
		for (const CDSLSymbol *target : targets)
		{
			auto inserted =
				m_shared_index_by_target.emplace(target, sourceIndex.first->second);
			if (!inserted.second && inserted.first->second != sourceIndex.first->second)
			{
				return false;
			}
		}
	}
	return true;
}

CExpression *
CDSLInstantiator::PexprFinalizeSharedInputs(CExpression *pexpr) const
{
	if (nullptr == pexpr)
	{
		return nullptr;
	}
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
CColRefArray *
CDSLInstantiator::PdrgpcrCopyOutputs(const CDSLOp *slot, CColRefArray *cols,
								    UlongToColRefMap *mapping) const
{
	if (m_origin)
	{
		auto *ctx = COptCtxt::PoctxtFromTLS();
		for (ULONG i = 0; i < cols->Size(); ++i)
		{
			auto *col = (*cols)[i];
			ULONG id = col->Id();
			if (!mapping->Find(&id))
				mapping->Insert(GPOS_NEW(m_mp) ULONG(id),
								ctx->PcrDSLCopy(m_origin, slot, col));
		}
	}
	return CUtils::PdrgpcrRemapAndCreate(m_mp, cols, mapping);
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
	BOOL fAlreadyBuilt = false;
	for (ULONG ul = 0; ul < m_pdrgpsymBuiltInputs->Size(); ul++)
	{
		if ((*m_pdrgpsymBuiltInputs)[ul] == psymTable)
		{
			fAlreadyBuilt = true;
			break;
		}
	}
	if (!fAlreadyBuilt)
	{
		const_cast<CDSLSymbol *>(psymTable)->AddRef();
		m_pdrgpsymBuiltInputs->Append(
			const_cast<CDSLSymbol *>(psymTable));
	}
	auto shared = m_shared_index_by_target.find(psymTarget);
	if (shared != m_shared_index_by_target.end())
	{
		CColRefArray *pdrgpcrFrom = PdrgpcrLiveOutput(m_mp, pexpr);
		ULONG &id = m_shared_ctes.ids[shared->second];
		if (id == gpos::ulong_max)
		{
			// Preprocessing the next producer marks CTEs with no consumers unused.
			id = COptCtxt::PoctxtFromTLS()->Pcteinfo()->next_id();
			(void) CXformUtils::PexprAddCTEProducer(m_mp, id, pdrgpcrFrom, pexpr);
		}
		CColRefArray *pdrgpcrConsumer = pdrgpcrFrom;
		if (fAlreadyBuilt)
		{
			UlongToColRefMap *phm = GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
			pdrgpcrConsumer = CUtils::PdrgpcrCopy(
				m_mp, pdrgpcrFrom, false /* fAllComputed */, phm);
			m_input_col_maps.emplace(pop, phm);
			pdrgpcrFrom->Release();
		}
		CExpression *pexprConsumer = CXformUtils::PexprCTEConsumer(
			m_mp, id, pdrgpcrConsumer);
		RecordBuiltInput(pop, pexprConsumer);
		return pexprConsumer;
	}
	if (!fAlreadyBuilt)
	{
		pexpr->AddRef();
		RecordBuiltInput(pop, pexpr);
		return pexpr;
	}

	// A repeated target occurrence denotes another range variable. Reusing the
	// same CColRefs would conflate both occurrences and, inside a SetOp, violate
	// the per-input column identity contract. Copy the complete subtree using a
	// fresh output-column map, as native ORCA distribution xforms do.
	const CColRefSet *outerRefs = pexpr->DeriveOuterReferences();
	if (!pexpr->DeriveOutputColumns()->IsDisjoint(outerRefs))
		return nullptr;  // One mapping cannot both rename and preserve the same column.
	CColRefArray *pdrgpcrFrom = pexpr->DeriveOutputColumns()->Pdrgpcr(m_mp);
	UlongToColRefMap *phm = GPOS_NEW(m_mp) UlongToColRefMap(m_mp);
	CColRefArray *pdrgpcrTo = PdrgpcrCopyOutputs(pop, pdrgpcrFrom, phm);
	// Range-local columns are fresh. References to an enclosing query keep its identity.
	CColRefSetIter outer(*outerRefs);
	while (outer.Advance())
	{
		CColRef *col = outer.Pcr();
		phm->Insert(GPOS_NEW(m_mp) ULONG(col->Id()), col);
	}
	CExpression *pexprCopy = pexpr->PexprCopyWithRemappedColumns(
		m_mp, phm, true /*must_exist*/);
	pdrgpcrTo->Release();
	m_input_col_maps.emplace(pop, phm);
	pdrgpcrFrom->Release();
	RecordBuiltInput(pop, pexprCopy);
	return pexprCopy;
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

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprBuild
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprBuild(const CDSLOp *pop, const CDSLModel *pmodel) const
{
	GPOS_ASSERT(nullptr != pop);

	switch (pop->Edslop())
	{
		case EdslopInput:
			return PexprBuildInput(pop, pmodel);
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

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprFreshRoot
//
//	@doc:
//		Cascades contract (CEngine::PgroupInsert): an xform result ROOT must be a
//		freshly-built CExpression (Pgexpr()==NULL); a memo-extracted node as root
//		trips the "A valid group is expected" assertion. CHILDREN may freely reuse
//		memo subtrees. Operator-eliminating rules (e.g. Filter(Input<t0>) ->
//		Input<t1>) build a target whose root IS a reused memo subtree, so we must
//		re-root it. Share the operator and keep its memo-bound children.
//		Deep-copying the subtree would make CEngine recursively insert every level
//		again; equivalent-group merging can then turn an ordinary ancestor/child
//		chain into a circular memo dependency. Operator sharing preserves all
//		metadata and column identities, as in CBinding::PexprFinalize. Fresh-rooted
//		targets (Filter/Join) are returned as-is.
//---------------------------------------------------------------------------
CExpression *
CDSLInstantiator::PexprFreshRoot(CExpression *pexpr)
{
	if (nullptr == pexpr || nullptr == pexpr->Pgexpr())
	{
		// already a freshly-built root (or NULL) — nothing to do.
		return pexpr;
	}

	// Only the CExpression must be fresh, not its operator.
	COperator *popFresh = pexpr->Pop();
	popFresh->AddRef();

	CExpressionArray *pdrgpexprChildren =
		GPOS_NEW(m_mp) CExpressionArray(m_mp, pexpr->Arity());
	for (ULONG ul = 0; ul < pexpr->Arity(); ul++)
	{
		CExpression *pexprChild = (*pexpr)[ul];
		pexprChild->AddRef();
		pdrgpexprChildren->Append(pexprChild);
	}
	CExpression *pexprFresh = GPOS_NEW(m_mp)
		CExpression(m_mp, popFresh, pdrgpexprChildren);
	for (auto &input : m_built_input_roots)
	{
		if (input.first == pexpr)
		{
			input.first = pexprFresh;
		}
	}
	pexpr->Release();
	return pexprFresh;
}

//---------------------------------------------------------------------------
//	@function:
//		CDSLInstantiator::PexprInstantiate
//---------------------------------------------------------------------------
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
	BuildAliasMap(prule);
	if (!FPrepareSharedInputs(prule, pmodel))
	{
		return nullptr;
	}
	const CDSLOp *popSrcRoot = prule->PfragSrc()->PopRoot();
	const CDSLOp *popTgtRoot = prule->PfragTgt()->PopRoot();
	const BOOL fVirtualDqaSource =
		EdslopProj == popSrcRoot->Edslop() && popSrcRoot->FDistinct() &&
		1 == popSrcRoot->UlChildren() &&
		EdslopInput == (*popSrcRoot)[0]->Edslop();
	const BOOL fVirtualDqaTarget =
		EdslopInput == popTgtRoot->Edslop() ||
		(EdslopProj == popTgtRoot->Edslop() && !popTgtRoot->FDistinct() &&
		 1 == popTgtRoot->UlChildren() &&
		 EdslopInput == (*popTgtRoot)[0]->Edslop());
	CExpression *pexprTgt = nullptr;
	if (nullptr != pmodel->PexprDistinctAgg())
	{
		// A DQA GbAgg is the ORCA representation of the *outer* WeTune
		// Agg(Proj*) pair. Only a rule replacing that virtual source root can be
		// reconstructed without inventing or discarding the surrounding Agg.
		if (!fVirtualDqaSource || !fVirtualDqaTarget)
		{
			return nullptr;
		}
		// The aggregate shell implements only removal of its inner dedup.
		// A computed projection or a different input must be built as written.
		const CDSLOp *targetInput = EdslopInput == popTgtRoot->Edslop()
			? popTgtRoot : (*popTgtRoot)[0];
		if (nullptr == targetInput->Pdrgpsym() || 1 != targetInput->Pdrgpsym()->Size() ||
			PsymResolve((*targetInput->Pdrgpsym())[0]) !=
				PsymResolve((*(*popSrcRoot)[0]->Pdrgpsym())[0]) ||
			(targetInput != popTgtRoot &&
			 (2 != popTgtRoot->Pdrgpsym()->Size() ||
			  PsymResolve((*popTgtRoot->Pdrgpsym())[0]) !=
				  PsymResolve((*popSrcRoot->Pdrgpsym())[0]) ||
			  PsymResolve((*popTgtRoot->Pdrgpsym())[1]) !=
				  PsymResolve((*popSrcRoot->Pdrgpsym())[1]))))
			return nullptr;
		pexprTgt = PexprWithoutDistinctAgg(
			m_mp, pmodel->PexprDistinctAgg());
	}
	else
	{
		pexprTgt = PexprBuild(popTgtRoot, pmodel);
	}

	const EDslOpKind edslopSrc = popSrcRoot->Edslop();
	const EDslOpKind edslopTgt = popTgtRoot->Edslop();

	// dedup drop: the source root was a redundant SELECT DISTINCT (pure-dedup
	// CLogicalGbAgg whose grouping cols form a key). PexprBuild produced the
	// resolved relational child (a bare Input target); wrap it in Select(child,
	// TRUE) to drop the GbAgg, exactly like ORCA's CXformSimplifyGbAgg::FDropGbAgg.
	// This keeps the memo group's output-column invariant: the trivial Select
	// outputs the child's columns (a superset of the GbAgg's grouping-only output),
	// which is the same substitution the native xform makes. The Select is a fresh
	// CExpression, so PexprFreshRoot returns it as-is (no remap needed).
	if (nullptr != pexprTgt && pmodel->FDedupDrop() &&
		EdslopProj == prule->PfragSrc()->PopRoot()->Edslop() &&
		prule->PfragSrc()->PopRoot()->FDistinct() &&
		!(EdslopProj == prule->PfragTgt()->PopRoot()->Edslop() &&
		  prule->PfragTgt()->PopRoot()->FDistinct()))
	{
		pexprTgt = GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp), pexprTgt,
			CPredicateUtils::PexprConjunction(m_mp, nullptr));
	}
	// A memo group cannot be replaced directly by one of its child groups.
	// Preserve the relational identity with the same trivial Select shell used
	// by CXformCTEAnchor2TrivialSelect.
	if (nullptr != pexprTgt && EdslopCTEAnchor == edslopSrc &&
		EdslopInput == edslopTgt)
	{
		pexprTgt = GPOS_NEW(m_mp) CExpression(
			m_mp, GPOS_NEW(m_mp) CLogicalSelect(m_mp), pexprTgt,
			CPredicateUtils::PexprConjunction(m_mp, nullptr));
	}
	CExpression *pexprResult =
		PexprFreshRoot(PexprFinalizeSharedInputs(pexprTgt));
	CollectTargetInputOrigins(pexprResult);
	if (nullptr != pexprResult)
	{
		if (pending)
		{
			GPOS_ASSERT(pending->ids.empty());
			pending->ids.swap(m_shared_ctes.ids);
		}
		else
		{
			m_shared_ctes.ids.clear();
		}
	}
	return pexprResult;
}
