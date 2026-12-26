//---------------------------------------------------------------------------
//	@filename:
//		CJoinRegionSpec.cpp
//---------------------------------------------------------------------------
#include "gpopt/xforms/CJoinRegionSpec.h"

#include "gpos/common/CAutoRef.h"
#include "gpos/common/CBitSetIter.h"

#include "gpopt/base/CColRefSet.h"
#include "gpopt/base/COptCtxt.h"
#include "gpopt/operators/CLogicalFullOuterJoin.h"
#include "gpopt/operators/CLogicalInnerJoin.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoin.h"
#include "gpopt/operators/CLogicalLeftAntiSemiJoinNotIn.h"
#include "gpopt/operators/CLogicalLeftOuterJoin.h"
#include "gpopt/operators/CLogicalLeftSemiJoin.h"
#include "gpopt/operators/CPredicateUtils.h"
#include "gpopt/search/CGroupExpression.h"

using namespace gpopt;

CJoinRegionSpec::CConflictRule::CConflictRule(CMemoryPool *mp,
										  const CBitSet *activate,
										  const CBitSet *required)
	: m_activate(GPOS_NEW(mp) CBitSet(mp, *activate)),
	  m_required(GPOS_NEW(mp) CBitSet(mp, *required))
{
}

CJoinRegionSpec::CConflictRule::~CConflictRule()
{
	m_activate->Release();
	m_required->Release();
}

CJoinRegionSpec::CEdge::CEdge(CMemoryPool *mp,
								  COperator::EOperatorId join_type,
								  const CBitSet *left, const CBitSet *right,
								  CExpression *predicate,
								  CExpression *notin_comparison)
	: m_join_type(join_type),
	  m_left(GPOS_NEW(mp) CBitSet(mp, *left)),
	  m_right(GPOS_NEW(mp) CBitSet(mp, *right)),
	  m_all(GPOS_NEW(mp) CBitSet(mp, *left)),
	  m_ses(nullptr),
	  m_tes(nullptr),
	  m_predicate(predicate),
	  m_notin_comparison(notin_comparison)
{
	GPOS_ASSERT(nullptr != predicate);
	m_all->Union(right);
	m_predicate->AddRef();
	if (nullptr != m_notin_comparison)
	{
		m_notin_comparison->AddRef();
	}
}

CJoinRegionSpec::CEdge::~CEdge()
{
	m_left->Release();
	m_right->Release();
	m_all->Release();
	CRefCount::SafeRelease(m_ses);
	CRefCount::SafeRelease(m_tes);
	m_predicate->Release();
	CRefCount::SafeRelease(m_notin_comparison);
	for (CConflictRule *rule : m_conflict_rules)
	{
		GPOS_DELETE(rule);
	}
}

BOOL
CJoinRegionSpec::CEdge::FMatchCut(const CBitSet *left, const CBitSet *right,
								  BOOL &swapped) const
{
	GPOS_ASSERT(nullptr != m_tes);
	swapped = false;
	if (!left || !right || !left->IsDisjoint(right) ||
		m_tes->IsDisjoint(left) || m_tes->IsDisjoint(right))
		return false;

	// Coverage and conflict rules depend on the union, not its orientation.
	// Inspect the required nodes once without allocating a union per edge.
	BOOL forward = true, reverse = true;
	CBitSetIter tes(*m_tes);
	while (tes.Advance())
	{
		const ULONG node = tes.Bit();
		const BOOL inLeft = left->Get(node);
		if (!inLeft && !right->Get(node)) return false;
		if (COperator::EopLogicalInnerJoin == m_join_type) continue;
		if (m_left->Get(node))
		{
			forward &= inLeft;
			reverse &= !inLeft;
		}
		if (m_right->Get(node))
		{
			forward &= !inLeft;
			reverse &= inLeft;
		}
		if (!forward && !reverse) return false;
	}
	for (const CConflictRule *rule : m_conflict_rules)
	{
		if (left->IsDisjoint(rule->Activate()) && right->IsDisjoint(rule->Activate()))
			continue;
		CBitSetIter required(*rule->Required());
		while (required.Advance())
			if (!left->Get(required.Bit()) && !right->Get(required.Bit())) return false;
	}
	swapped = !forward;
	return true;
}

CJoinRegionSpec::CJoinRegionSpec(CMemoryPool *mp)
	: m_mp(mp),
	  m_atoms(GPOS_NEW(mp) CExpressionArray(mp)),
	  m_built(false),
	  m_pure_inner(true),
	  m_cdc_supported(true),
	  m_external_dependencies(false),
	  m_dependency_count(0)
{
}

CJoinRegionSpec::~CJoinRegionSpec()
{
	for (CEdge *edge : m_edges)
	{
		GPOS_DELETE(edge);
	}
	for (CBitSet *dependencies : m_dependencies)
	{
		dependencies->Release();
	}
	m_atoms->Release();
}

// A DSL binding can expose synthetic children. Only reuse the original
// Memo entry when every edge still names the exact stored group.
static BOOL
FExactBinding(CExpression *expr)
{
	auto *bound = expr->Pgexpr();
	// A later alternative can expose columns absent from the group's cached properties.
	if (0 != bound->Id() || bound->Pgroup()->PgroupNextDuplicate() != bound->Pgroup())
		return false;
	if (bound->Pop() != expr->Pop() || bound->Arity() != expr->Arity() ||
		bound->PgexprDuplicate() || bound->Pgroup()->FDuplicateGroup())
		return false;

	// Experiments record duplicate intermediate insertions as dependencies.
	auto *context = COptCtxt::PoctxtFromTLS();
	if (context && context->FHasDSLStatsExperiment())
		return false;

	for (ULONG i = 0; i < expr->Arity(); ++i)
	{
		auto *child = (*expr)[i]->Pgexpr();
		if (!child || child->Pgroup() != (*bound->Pdrgpgroup())[i] ||
			child->Pgroup()->FDuplicateGroup())
			return false;
	}
	return true;
}

CExpression *
CJoinRegionSpec::PexprMarkDPHyperRegions(CMemoryPool *mp, CExpression *expr,
										BOOL include_complex,
										BOOL parent_is_join,
										BOOL preserve_bindings)
{
	GPOS_CHECK_STACK_SIZE;
	GPOS_ASSERT(nullptr != mp && nullptr != expr);
	// A bound leaf stays opaque even when its operator is a join.
	if (0 == expr->Arity() || (preserve_bindings && nullptr != expr->Pgexpr()))
	{
		expr->AddRef();
		return expr;
	}
	const COperator::EOperatorId op_id = expr->Pop()->Eopid();
	const BOOL is_join_op = COperator::EopLogicalInnerJoin == op_id ||
							(include_complex && FCDCSupportedJoin(op_id));
	// A subquery predicate is not a join-graph edge.  Keep this join as a
	// region boundary until subquery unnesting turns it into relational input.
	const BOOL is_join =
		is_join_op &&
		!(3 == expr->Arity() && (*expr)[2]->DeriveHasSubquery());
	auto *join = is_join ? CLogicalJoin::PopConvert(expr->Pop()) : nullptr;
	const BOOL region_root = !parent_is_join;
	const BOOL retag = join && (!join->FDPHyperRegionMember() ||
								 join->FDPHyperRegionRoot() != region_root);
	CAutoRef<CExpressionArray> children;
	if (retag || (expr->Pgexpr() && !FExactBinding(expr)))
		children = GPOS_NEW(mp) CExpressionArray(mp, expr->Arity());
	for (ULONG child = 0; child < expr->Arity(); ++child)
	{
		CAutoRef<CExpression> marked(PexprMarkDPHyperRegions(
			mp, (*expr)[child], include_complex, is_join && child < 2,
			preserve_bindings));
		if (!children.Value())
		{
			if (marked.Value() == (*expr)[child])
				continue;
			children = GPOS_NEW(mp) CExpressionArray(mp, expr->Arity());
			for (ULONG i = 0; i < child; ++i)
			{
				(*expr)[i]->AddRef();
				children->Append((*expr)[i]);
			}
		}
		children->Append(marked.Reset());
	}
	if (!children.Value())
	{
		expr->AddRef();
		return expr;
	}

	COperator *op = nullptr;
	if (retag)
	{
		switch (op_id)
		{
			case COperator::EopLogicalInnerJoin:
				op = GPOS_NEW(mp) CLogicalInnerJoin(
					mp, join->OriginXform(), true, region_root);
				break;
			case COperator::EopLogicalLeftOuterJoin:
				op = GPOS_NEW(mp) CLogicalLeftOuterJoin(
					mp, join->OriginXform(), true, region_root);
				break;
			case COperator::EopLogicalLeftSemiJoin:
				op = GPOS_NEW(mp) CLogicalLeftSemiJoin(
					mp, join->OriginXform(), true, region_root);
				break;
			case COperator::EopLogicalLeftAntiSemiJoin:
				op = GPOS_NEW(mp) CLogicalLeftAntiSemiJoin(
					mp, join->OriginXform(), true, region_root);
				break;
			case COperator::EopLogicalLeftAntiSemiJoinNotIn:
			{
				CExpression *comparison =
					CLogicalLeftAntiSemiJoinNotIn::PopConvert(expr->Pop())
						->PexprNotInComparison();
				if (nullptr == comparison)
				{
					op = GPOS_NEW(mp) CLogicalLeftAntiSemiJoinNotIn(
						mp, join->OriginXform(), true, region_root);
				}
				else
				{
					comparison->AddRef();
					op = GPOS_NEW(mp) CLogicalLeftAntiSemiJoinNotIn(
						mp, comparison, join->OriginXform(), true, region_root);
				}
				break;
			}
			case COperator::EopLogicalFullOuterJoin:
				op = GPOS_NEW(mp) CLogicalFullOuterJoin(
					mp, join->OriginXform(), true, region_root);
				break;
			default:
				GPOS_ASSERT(!"Unsupported mixed DPHyper join type");
		}
	}
	else
	{
		expr->Pop()->AddRef();
		op = expr->Pop();
	}
	return GPOS_NEW(mp) CExpression(mp, op, children.Reset());
}

BOOL
CJoinRegionSpec::FSupportedBinaryJoin(COperator::EOperatorId op_id)
{
	switch (op_id)
	{
		case COperator::EopLogicalInnerJoin:
		case COperator::EopLogicalLeftOuterJoin:
		case COperator::EopLogicalLeftSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoinNotIn:
		case COperator::EopLogicalFullOuterJoin:
		case COperator::EopLogicalRightOuterJoin:
			return true;

		default:
			return false;
	}
}

BOOL
CJoinRegionSpec::FCDCSupportedJoin(COperator::EOperatorId op_id)
{
	switch (op_id)
	{
		case COperator::EopLogicalInnerJoin:
		case COperator::EopLogicalLeftOuterJoin:
		case COperator::EopLogicalLeftSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoin:
		case COperator::EopLogicalLeftAntiSemiJoinNotIn:
		case COperator::EopLogicalFullOuterJoin:
			return true;

		default:
			return false;
	}
}

BOOL
CJoinRegionSpec::FInnerJoin(COperator::EOperatorId op_id)
{
	return COperator::EopLogicalInnerJoin == op_id;
}

CBitSet *
CJoinRegionSpec::PbsPredicateCover(CExpression *predicate) const
{
	CBitSet *cover = GPOS_NEW(m_mp) CBitSet(m_mp);
	CColRefSet *used = predicate->DeriveUsedColumns();
	for (ULONG node = 0; node < m_atoms->Size(); ++node)
	{
		if (!used->IsDisjoint((*m_atoms)[node]->DeriveOutputColumns()))
		{
			(void) cover->ExchangeSet(node);
		}
	}
	return cover;
}

CColRefSet *
CJoinRegionSpec::PcrsNodes(const CBitSet *nodes) const
{
	CColRefSet *columns = GPOS_NEW(m_mp) CColRefSet(m_mp);
	CBitSetIter iter(*nodes);
	while (iter.Advance())
	{
		columns->Union((*m_atoms)[iter.Bit()]->DeriveOutputColumns());
	}
	return columns;
}

BOOL
CJoinRegionSpec::FNullRejecting(const CEdge *edge,
								const CBitSet *nodes) const
{
	CAutoRef<CColRefSet> columns(PcrsNodes(nodes));
	return CPredicateUtils::FNullRejecting(m_mp, edge->Predicate(),
										 columns.Value());
}

BOOL
CJoinRegionSpec::FAssociative(const CEdge *left,
								 const CEdge *right) const
{
	const COperator::EOperatorId left_type = left->JoinType();
	const COperator::EOperatorId right_type = right->JoinType();
	if ((COperator::EopLogicalLeftOuterJoin == left_type ||
		 COperator::EopLogicalFullOuterJoin == left_type) &&
		COperator::EopLogicalLeftOuterJoin == right_type)
	{
		return FNullRejecting(right, right->Left());
	}
	if (COperator::EopLogicalFullOuterJoin == left_type &&
		COperator::EopLogicalFullOuterJoin == right_type)
	{
		return FNullRejecting(left, left->Right()) &&
			   FNullRejecting(right, right->Left());
	}
	return FInnerJoin(left_type) &&
		   COperator::EopLogicalFullOuterJoin != right_type;
}

BOOL
CJoinRegionSpec::FLeftAsscom(const CEdge *left,
								const CEdge *right) const
{
	const COperator::EOperatorId left_type = left->JoinType();
	const COperator::EOperatorId right_type = right->JoinType();
	if (COperator::EopLogicalLeftOuterJoin == left_type)
	{
		return COperator::EopLogicalFullOuterJoin != right_type ||
			   FNullRejecting(left, left->Left());
	}
	if (COperator::EopLogicalFullOuterJoin == left_type)
	{
		if (COperator::EopLogicalLeftOuterJoin == right_type)
		{
			return FNullRejecting(right, right->Right());
		}
		if (COperator::EopLogicalFullOuterJoin == right_type)
		{
			return FNullRejecting(left, left->Left()) &&
				   FNullRejecting(right, right->Left());
		}
		return false;
	}
	return COperator::EopLogicalFullOuterJoin != right_type;
}

BOOL
CJoinRegionSpec::FRightAsscom(const CEdge *left,
								 const CEdge *right) const
{
	if (COperator::EopLogicalFullOuterJoin == left->JoinType() &&
		COperator::EopLogicalFullOuterJoin == right->JoinType())
	{
		return FNullRejecting(left, left->Right()) &&
			   FNullRejecting(right, right->Right());
	}
	return FInnerJoin(left->JoinType()) && FInnerJoin(right->JoinType());
}

CBitSet *
CJoinRegionSpec::PbsIntersectIfNotDegenerate(
	const CBitSet *used, const CBitSet *available) const
{
	CBitSet *result = GPOS_NEW(m_mp) CBitSet(m_mp, *used);
	result->Intersection(available);
	if (0 == result->Size())
	{
		result->Release();
		result = GPOS_NEW(m_mp) CBitSet(m_mp, *available);
	}
	return result;
}

void
CJoinRegionSpec::AddConflictRule(CEdge *edge, const CBitSet *activate,
								 const CBitSet *required)
{
	GPOS_ASSERT(0 < activate->Size() && 0 < required->Size());
	edge->m_conflict_rules.push_back(
		GPOS_NEW(m_mp) CConflictRule(m_mp, activate, required));
}

void
CJoinRegionSpec::AbsorbConflictRules(CEdge *edge)
{
	BOOL changed = true;
	while (changed)
	{
		changed = false;
		for (const CConflictRule *rule : edge->m_conflict_rules)
		{
			if (!edge->m_tes->IsDisjoint(rule->Activate()) &&
				!edge->m_tes->ContainsAll(rule->Required()))
			{
				edge->m_tes->Union(rule->Required());
				changed = true;
			}
		}
	}

	auto iter = edge->m_conflict_rules.begin();
	while (iter != edge->m_conflict_rules.end())
	{
		CConflictRule *rule = *iter;
		if (edge->m_tes->ContainsAll(rule->Required()))
		{
			GPOS_DELETE(rule);
			iter = edge->m_conflict_rules.erase(iter);
		}
		else
		{
			++iter;
		}
	}
}

void
CJoinRegionSpec::BuildEligibility(CEdge *edge)
{
	edge->m_ses = PbsPredicateCover(edge->Predicate());
	edge->m_tes = GPOS_NEW(m_mp) CBitSet(m_mp, *edge->m_ses);
	for (CEdge *child : m_edges)
	{
		if (child == edge)
		{
			break;
		}
		if (edge->Left()->ContainsAll(child->All()))
		{
			if (!FAssociative(child, edge))
			{
				CAutoRef<CBitSet> required(PbsIntersectIfNotDegenerate(
					child->SES(), child->Left()));
				AddConflictRule(edge, child->Right(), required.Value());
			}
			if (!FLeftAsscom(child, edge))
			{
				CAutoRef<CBitSet> required(PbsIntersectIfNotDegenerate(
					child->SES(), child->Right()));
				AddConflictRule(edge, child->Left(), required.Value());
			}
		}
		else if (edge->Right()->ContainsAll(child->All()))
		{
			if (!FAssociative(edge, child))
			{
				CAutoRef<CBitSet> required(PbsIntersectIfNotDegenerate(
					child->SES(), child->Right()));
				AddConflictRule(edge, child->Left(), required.Value());
			}
			if (!FRightAsscom(edge, child))
			{
				CAutoRef<CBitSet> required(PbsIntersectIfNotDegenerate(
					child->SES(), child->Left()));
				AddConflictRule(edge, child->Right(), required.Value());
			}
		}
	}

	AbsorbConflictRules(edge);
	if (edge->m_tes->IsDisjoint(edge->Left()))
	{
		edge->m_tes->Union(edge->Left());
		AbsorbConflictRules(edge);
	}
	if (edge->m_tes->IsDisjoint(edge->Right()))
	{
		edge->m_tes->Union(edge->Right());
		AbsorbConflictRules(edge);
	}
}

void
CJoinRegionSpec::BuildDependencies()
{
	GPOS_ASSERT(m_dependencies.empty());
	m_dependencies.reserve(m_atoms->Size());
	for (ULONG node = 0; node < m_atoms->Size(); ++node)
	{
		CBitSet *dependencies = GPOS_NEW(m_mp) CBitSet(m_mp);
		m_dependencies.push_back(dependencies);
		CAutoRef<CColRefSet> unresolved(GPOS_NEW(m_mp) CColRefSet(
			m_mp, *(*m_atoms)[node]->DeriveOuterReferences()));
		for (ULONG provider = 0;
			 0 < unresolved->Size() && provider < m_atoms->Size(); ++provider)
		{
			if (provider == node)
			{
				continue;
			}
			CColRefSet *outputs = (*m_atoms)[provider]->DeriveOutputColumns();
			if (unresolved->FIntersects(outputs))
			{
				(void) dependencies->ExchangeSet(provider);
				++m_dependency_count;
				unresolved->Exclude(outputs);
			}
		}
		if (0 < unresolved->Size())
		{
			m_external_dependencies = true;
		}
	}
}

CBitSet *
CJoinRegionSpec::PbsCollect(CExpression *expr)
{
	const COperator::EOperatorId op_id = expr->Pop()->Eopid();
	if (!FSupportedBinaryJoin(op_id) || 3 != expr->Arity())
	{
		const ULONG node_id = m_atoms->Size();
		expr->AddRef();
		m_atoms->Append(expr);
		CBitSet *atom = GPOS_NEW(m_mp) CBitSet(m_mp);
		(void) atom->ExchangeSet(node_id);
		return atom;
	}

	CAutoRef<CBitSet> left(PbsCollect((*expr)[0]));
	CAutoRef<CBitSet> right(PbsCollect((*expr)[1]));
	CExpression *notin_comparison =
		COperator::EopLogicalLeftAntiSemiJoinNotIn == op_id
			? CLogicalLeftAntiSemiJoinNotIn::PopConvert(expr->Pop())
				  ->PexprNotInComparison()
			: nullptr;
	m_edges.push_back(GPOS_NEW(m_mp)
						  CEdge(m_mp, op_id, left.Value(), right.Value(),
								(*expr)[2], notin_comparison));
	if (COperator::EopLogicalInnerJoin != op_id)
	{
		m_pure_inner = false;
	}
	if (!FCDCSupportedJoin(op_id))
	{
		m_cdc_supported = false;
	}

	CBitSet *result = GPOS_NEW(m_mp) CBitSet(m_mp, *left.Value());
	result->Union(right.Value());
	return result;
}

BOOL
CJoinRegionSpec::Build(CExpression *root)
{
	GPOS_ASSERT(!m_built);
	GPOS_ASSERT(nullptr != root);
	m_built = true;
	if (!FSupportedBinaryJoin(root->Pop()->Eopid()) || 3 != root->Arity())
	{
		return false;
	}

	CAutoRef<CBitSet> all_nodes(PbsCollect(root));
	const BOOL valid = 2 <= m_atoms->Size() && !m_edges.empty() &&
					   all_nodes->Size() == m_atoms->Size();
	if (valid)
	{
		BuildDependencies();
	}
	if (valid && m_cdc_supported)
	{
		for (CEdge *edge : m_edges)
		{
			BuildEligibility(edge);
		}
	}
	return valid;
}
