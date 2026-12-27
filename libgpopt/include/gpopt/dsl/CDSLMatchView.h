//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLMatchView.h
//
//	@doc:
//		Adapters between ORCA expression shapes and the rule DSL. Scalar
//		recognition and capture identity live in match/CDSLMatchViewScalar.cpp;
//		plan adapters may allocate transient trees under their documented guards.
//		Neither path modifies the input tree or Memo, or depends on a rule id.
//		Matchers own symbol binding; callers own allocated view results.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLMatchView_H
#define GPOPT_CDSLMatchView_H

#include "gpos/base.h"
#include "gpos/common/CAutoRef.h"
#include "gpos/task/IWorker.h"

#include "gpopt/base/CWindowFrame.h"
#include "gpopt/dsl/CDSLEnums.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

class COrderSpec;
class CScalarAggFunc;

class CDSLMatchView
{
public:
	// Exact one-column SQL result, excluding implicit system columns.
	static BOOL FSingleValueOutput(CExpression *expression, const CColRef *column);
	// Owned exact SELECT views of selected result columns, in order. Retain
	// computed outputs and every child; never peel unrelated projections.
	static CExpression *PexprSingleColumnProject(CMemoryPool *mp,
		CExpression *expression, const CColRef *column);
	static CExpression *PexprColumnProject(CMemoryPool *mp,
		CExpression *expression, const CColRefArray *columns);
	// Native eager scalar calls only; no lazy, set-returning or volatile heads.
	// Typed subquery operands are checked separately. Reuse the resolved operator.
	static BOOL FScalarCall(const CExpression *expression);
	// Compare and quantified forms preserve the same typed comparison head.
	static BOOL FCompareOperator(gpmd::IMDId *comparison);
	// SQL value carrier, not a scalar structural node (lists, CASE arms, etc.).
	// This is a kind check, not recursive type/phase/scope admission.
	static BOOL FScalarValue(const CExpression *expression);
	// Actual value typmod; scalar subqueries inherit it from the selected column.
	static INT ScalarValueTypeModifier(const CExpression *expression);
	// Predicate captures must be Boolean values, including nullable ones.
	static BOOL FBooleanValue(const CExpression *expression);
	static BOOL FCallArgumentTypes(const CExpression *source,
		const CExpressionArray *arguments);
	static BOOL FSameCallHead(const CExpression *left, const CExpression *right);
	// Quantified comparison adapter: preserve the selected output and scalar
	// type; both row production and the repeated left operand must be total.
	static BOOL FQuantifiedInputs(const CExpression *source, CExpression *query,
		const CExpressionArray *arguments, const CColRef *output);
	// Flattening a quantified comparison into Apply must not shadow its outer argument.
	static BOOL FQuantifiedScope(CExpression *query, const CColRef *output, CExpression *argument);
	static BOOL FSelectedSubqueryInput(CExpression *query, const CColRef *output);
	// Exact captured-tree equality, including native call metadata omitted by
	// CExpression::Matches. Shared by repeated bindings and explicit Eq.
	static BOOL FSameWindowFrames(const CWindowFrameArray *left, const CWindowFrameArray *right);
	static BOOL FSameCapturedExpression(const CExpression *left, const CExpression *right);

	// Non-owning aggregate/HAVING projection of either GbAgg or
	// Select(GbAgg, predicate).
	struct SAggregate
	{
		CExpression *m_pexprAgg;
		CExpression *m_pexprHaving;
	};

	// Non-owning projection of ORCA's fused LogicalLimit representation.
	struct SOrderLimit
	{
		CExpression *m_pexprChild;
		CExpression *m_pexprOffset;
		CExpression *m_pexprCount;
		const COrderSpec *m_pos;
		BOOL m_fHasLimit;
	};

private:
	struct SJoinStep
	{
		CExpression *parent;
		ULONG side;
		const SJoinStep *outer;
	};

	static CExpression *PexprLiftedInput(CMemoryPool *mp, CExpression *carrier,
		const SJoinStep *path);

public:
	CDSLMatchView() = delete;

	// Decode a direct GbAgg/GbAggDeduplicate, or (when allowed)
	// Select(GbAgg, HAVING).
	static BOOL FAggregate(CExpression *pexpr, BOOL fAllowHaving,
						 SAggregate *pview);
	// Named SQL aggregates consume rows, not partial transition states.
	// An opaque function binding instead retains the complete native function.
	static BOOL FAggFuncMatches(CMemoryPool *mp, EDslAggFuncKind kind,
							const CScalarAggFunc *function);

	// Decode one safe global LogicalLimit, including its fused order property.
	static BOOL FOrderLimit(CExpression *pexpr, SOrderLimit *pview);

	// Return the DSL direction for an ORCA order that uses the metadata default
	// comparator and NULL placement on every key. Mixed/custom orders have no
	// lossless DSL view.
	static EDslSortDir EdslsortDefault(const COrderSpec *pos);

	// Filter routing accepts only uncast column pairs and ignores residuals.
	static void ExtractPlainJoinKeys(CExpression *join, CColRefArray *lhs,
		CColRefArray *rhs);
	// Keyed joins allow binary coercions. Retain exact comparison objects if
	// requested. A null residual sink rejects any non-key conjunct. Discard
	// partial output on failure. Appended expressions carry owned references.
	static BOOL FSplitJoinPredicate(CExpression *predicate, CExpression *left,
		CColRefArray *lhs, CColRefArray *rhs, CExpressionArray *residual,
		CExpressionArray *equalities = nullptr);
	static BOOL FAlignJoinKeys(const CColRefArray *expectedLeft, const CColRefArray *expectedRight,
		CColRefArray *left, CColRefArray *right, BOOL reorder);
	static BOOL FLocalJoinPredicate(CExpression *join);

	// Decode exactly the column-vector NullSafeEq constructor, including its
	// default comparison metadata. No flattening, deduplication or reordering.
	// On success the caller owns both arrays; on failure both outputs are NULL.
	static BOOL FNullSafeEqColumns(CMemoryPool *mp, const CExpression *pexpr,
								 CColRefArray **left, CColRefArray **right);
	// Legacy NULL-safe equality may use native casts; unavailable comparisons
	// must reject both a constraint check and target construction, not throw.
	static BOOL FNullSafeEqComparableColumns(const CColRefArray *left,
										   const CColRefArray *right);

	// Return the borrowed logical input of a pure Global dedup, skipping only
	// compatible, function-free Local dedup stages. Never changes memo members.
	static CExpression *PexprDedupInput(CExpression *pexprDedup);
	static CExpression *PexprDedupInput(CExpression *input, const CColRefArray *globalKeys);

	// Recognize the memo-safe identity marker Select(pure-global-dedup, TRUE).
	// The returned expression and grouping array are non-owning.
	static BOOL FDedupIdentity(CExpression *pexpr,
						   CExpression **ppexprDedup,
						   CColRefArray **ppdrgpcrGrouping);

	// A removed redundant Proj* is carried through the memo-free RBO as
	// Select(child, TRUE). When child already has a key, deduplicating all of its
	// output columns is an equivalent nested Proj* view. The returned child is
	// non-owning; the matcher remains responsible for binding its output schema.
	static BOOL FDroppedDedupIdentity(CExpression *pexpr,
							 CExpression **ppexprChild);

	// Peel an unmentioned chain of LogicalLimit shells below a Project. Both
	// returned pointers are non-owning; the first shell is NULL when none exists.
	static CExpression *PexprPeelOrderLimit(CExpression *pexpr,
										 CExpression **ppexprFirstShell);

	// Scalar subquery shape predicates shared by Exists and InSub adapters.
	static BOOL FDirectExists(CExpression *pexpr);
	static BOOL FPlainEqAny(CExpression *pexpr);

	// Reify the binary comparison carried by a scalar ANY/ALL node.
	static CExpression *PexprQuantifiedComparison(CMemoryPool *mp,
									CExpression *pexprSubquery);

	// Build the metadata-defined inverse of a binary comparison. This adapts
	// ORCA's non-correlated ALL/NotIn carrier without assuming a comparison
	// family such as equality.
	static CExpression *PexprInverseComparison(CMemoryPool *mp,
										   CExpression *pexprCmp);

	// Lower a Select, Project, or GbAgg containing one or more subqueries through
	// ORCA's production handler. Select callers retain the scalar-only default;
	// Project and aggregate value contexts may mix scalar, existential, and
	// quantified subqueries. The caller owns the returned normalized expression.
	static CExpression *PexprLowerSubqueries(
		CMemoryPool *mp, CExpression *pexprUnary,
		BOOL fEnforceCorrelatedApply = false, BOOL fScalarOnly = true);

	// Clone a Select or LeftSemiApplyIn carrier with a replacement outer
	// relation. The caller owns the returned transient expression.
	static CExpression *PexprRebaseInSubCarrier(CMemoryPool *mp,
										  CExpression *pexprCarrier,
										  CExpression *pexprRel);

	// LeftSemiApplyIn may store its membership comparison in the top inner
	// Select while its scalar child is TRUE. Expose the equivalent ordinary
	// Apply shape without changing the memo. The caller owns the result.
	static CExpression *PexprApplyInPredicate(CMemoryPool *mp,
									 CExpression *pexprApply);

	// Expose correlated or subquery InnerJoin ON conjuncts as a Filter, retaining
	// ordinary local conjuncts in the InnerJoin. This exact relational identity
	// gives the DSL one canonical predicate view.
	// Complete-predicate mode keeps the original ON tree and requires a total,
	// deterministic input, so typed patterns never inherit conjunct extraction.
	// The caller owns the transient expression.
	static CExpression *PexprCorrelatedInnerJoinFilter(
		CMemoryPool *mp, CExpression *pexprJoin, BOOL fCompletePredicate = false);

	// A tail uses fresh columns for repeated reads, or the original output
	// schema when a positional projection restores the set's column names.
	static CExpression *PexprUnionAllTail(CMemoryPool *mp, CExpression *pexprSetOp,
										CColRefArray *aliases);

	// Expose an n-ary Union/UnionAll as a binary head plus a UnionAll tail.
	// Set-op associativity makes this view exact, and using a bag-union tail is
	// valid for both outer UNION DISTINCT and UNION ALL. The caller owns the
	// transient expression; NULL means the input is not an n-ary set-op.
	static CExpression *PexprBinarySetOp(CMemoryPool *mp,
									 CExpression *pexprSetOp);

	// Expose a pure, global full-row dedup over UnionAll as the canonical DSL
	// Union* operator. This is an exact semantic view only when the grouping
	// columns are precisely the set-op output and the aggregate list is empty.
	// The caller owns the transient expression; NULL means no safe view.
	static CExpression *PexprDistinctUnion(CMemoryPool *mp,
									  CExpression *pexprGbAgg);

	// Test carriers in preorder. Build a borrowed view only for eligible
	// carriers and stop at the first match. Only the preserved side of a
	// left join is transparent. The input and Memo are never modified.
	template <class Eligible, class Match>
	static BOOL FVisitJoinSpine(CMemoryPool *mp, CExpression *root,
		COperator::EOperatorId carrier, const Eligible &eligible, const Match &match)
	{
		const auto visit = [&](const auto &self, CExpression *node,
			const SJoinStep *path, ULONG depth) -> BOOL {
			GPOS_CHECK_STACK_SIZE;
			if (64 <= depth)
				return false;
			const auto id = node->Pop()->Eopid();
			if (id == carrier)
			{
				if (0 < node->Arity() && eligible(node))
				{
					CAutoRef<CExpression> input(PexprLiftedInput(mp, node, path));
					if (match(node, input.Value()))
						return true;
				}
				if (COperator::EopLogicalSelect != id)
					return false;
			}

			const BOOL inner = COperator::EopLogicalInnerJoin == id;
			const BOOL join = inner || COperator::EopLogicalLeftOuterJoin == id;
			if ((!join && COperator::EopLogicalSelect != id) ||
				node->Arity() != (join ? 3u : 2u))
				return false;
			const ULONG sides = inner ? 2 : 1;
			for (ULONG i = 0; i < sides; ++i)
			{
				const SJoinStep step{node, i, path};
				if (self(self, (*node)[i], &step, depth + 1))
					return true;
			}
			return false;
		};
		return visit(visit, root, nullptr, 0);
	}
};
}  // namespace gpopt

#endif  // !GPOPT_CDSLMatchView_H
