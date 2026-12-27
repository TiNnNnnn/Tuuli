//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLInstantiator.h
//
//	@doc:
//		Stage ③ of the three-stage rewrite (WeTune Instantiation): build the
//		rule's TARGET expression from the bindings the matcher recorded on the
//		CDSLModel. This is what actually produces the rewritten plan the xform
//		hands to ORCA.
//
//		Resolve source captures, target aliases and typed expression bindings;
//		unmigrated constraints use isolated legacy recipes. Operator builders
//		retain native column identities and validate target metadata and scope.
//		Input subtrees are shared with AddRef; fresh outputs and remapping are
//		handled by the column resolver. Legacy Filter views preserve unmatched
//		conjuncts, while explicit scalar bindings build the declared expression.
//		PexprFreshRoot handles reused roots at the Memo boundary.
//
//		Successful construction is not an equivalence proof. RuleEngine applies
//		additional Memo/output guards; conditional FormalSQL evidence requires
//		its own instance obligations and is not authorized by this builder.
//---------------------------------------------------------------------------
#ifndef GPOPT_CDSLInstantiator_H
#define GPOPT_CDSLInstantiator_H

#include "gpos/base.h"

#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "gpopt/dsl/CDSLModel.h"
#include "gpopt/dsl/CDSLProvenance.h"
#include "gpopt/dsl/CDSLPendingCTEs.h"
#include "gpopt/dsl/CDSLRule.h"
#include "gpopt/dsl/CDSLSymbolMap.h"
#include "gpopt/operators/CExpression.h"

namespace gpopt
{
using namespace gpos;

class COrderSpec;

//---------------------------------------------------------------------------
//	@class:
//		CDSLInstantiator
//
//	@doc:
//		Builds a rule's target expression from a populated model. Construct per
//		instantiation with the (per-optimization) pool it should allocate in.
//		One state/ownership model, separate implementation units:
//		  Instantiator / Inputs: dispatch, input occurrences and Memo contracts.
//		  Bindings / Constraints / Columns: construction, guards and remapping.
//		  Compute / Projection / Relational / Join / Subquery: operator builders.
//		  Legacy: constraint-defined expression recipes for unmigrated rules.
//		Relational legacy adapters remain in the corresponding operator unit;
//		moving files does not make those paths safe to delete yet.
//---------------------------------------------------------------------------
class CDSLInstantiator
{
private:
	CMemoryPool *m_mp;
	const CGroupExpression *m_origin;

	// One predicate partition fits inline. Additional bindings spill to the pool.
	mutable CDSLSymbolMap<CColRefArray, 4> m_derived_columns;
	mutable CDSLSymbolMap<CExpression, 2> m_derived_expressions;

	// Only a full constraint pass binds a single model for its entire lifetime.
	const CDSLModel *m_constraint_model = nullptr;
	ULONG m_published_columns = 0;

	// Rule currently being instantiated (not owned). Used to associate a target
	// Filter's predicate template with the attrs vector of its source Filter.
	const CDSLRule *m_prule;

	// Source Input symbols already materialized while walking the target. A
	// second target occurrence is a fresh relational occurrence and therefore
	// needs independent CColRefs, even when TableEq points at the same source.
	mutable const CDSLSymbol *m_first_inputs[2] = {};
	mutable std::unordered_set<const CDSLSymbol *> m_other_inputs;
	BOOL FFirstOccurrence(const CDSLSymbol *source) const;
	// Exact old-to-new column maps for repeated target Input nodes (owned).
	mutable std::unordered_map<const CDSLOp *, UlongToColRefMap *>
		m_input_col_maps;

	mutable CDSLPendingCTEs m_shared_ctes;
	mutable std::vector<const CDSLOp *> m_elided_unary;

	// Populated only for tracing: exact target-template Input anchors and the
	// corresponding roots in the instantiated expression.
	CDSLTargetInputOriginArray *m_pinput_origins;
	std::unordered_map<const CDSLOp *, std::string> m_target_input_paths;
	mutable std::vector<std::pair<const CExpression *, std::string> >
		m_built_input_roots;
	void IndexTargetInputs(const CDSLOp *pop, const std::string &path);
	void RecordBuiltInput(const CDSLOp *pop, const CExpression *pexpr) const;
	BOOL FFindExpressionPath(const CExpression *root,
							 const CExpression *target,
							 std::string *path) const;
	void CollectTargetInputOrigins(const CExpression *root);

	enum class EPorts { Guard, Columns, Partition, Outputs };
	BOOL FBindPorts(const CDSLConstraint *constraint, CDSLModel *model, EPorts ports);
	BOOL FBindSlice(const CDSLSymbolArray *ports, CDSLModel *model);
	BOOL FBindRank(const CDSLSymbolArray *ports, CDSLModel *model);

	BOOL FPrepareSharedInputs(const CDSLRule *prule,
						  const CDSLModel *pmodel);
	CExpression *PexprFinalizeSharedInputs(CExpression *pexpr) const;

	// resolve a (possibly target-side) symbol to the source symbol whose binding
	// it should reuse; returns psym itself if it has no alias (already source).
	const CDSLSymbol *PsymResolve(const CDSLSymbol *psym) const;

	// Compatibility boundary: called only after the common resolvers have
	// handled captures, aliases and non-legacy definitions. Typed construction
	// failure MUST NOT retry these recipes. Operand resolution stays shared.
	CColRefArray *PdrgpcrFromLegacyEquality(const CDSLSymbol *psym,
		const CDSLModel *pmodel, ULONG ulDepth, BOOL *implicit = nullptr) const;
	CExpression *PexprResolveLegacyExpr(const CDSLSymbol *psym,
		const CDSLModel *pmodel, ULONG ulDepth) const;

	ULONG UlBindingDepthLimit() const;

	// Resolve typed scalar references/BoolValue to an owned expression, or
	// materialize the legacy ScalarOne/ScalarZero constants.
	CExpression *PexprResolveScalar(const CDSLSymbol *psym,
								 const CDSLModel *pmodel, ULONG depth = 0) const;
	CExpressionArray *PdrgpexprResolveArguments(const CDSLSymbol *symbol,
		const CDSLModel *model, ULONG depth) const;
	CExpression *PexprResolveContext(const CDSLSymbol *symbol,
		const CDSLModel *model, ULONG depth) const;
	CExpression *PexprResolveWindow(const CDSLSymbol *symbol,
		const CDSLModel *model) const;
	CExpressionArray *PdrgpexprResolveFunctions(const CDSLSymbol *symbol,
		const CDSLModel *model) const;

	// Resolve a bound/aliased predicate or construct a typed target expression.
	// Unmigrated constraint recipes delegate to the legacy resolver. Owns result.
	CExpression *PexprResolvePredicate(const CDSLSymbol *psym,
									const CDSLModel *pmodel,
									ULONG ulDepth = 0) const;
	// Shared exact unary construction for typed and legacy definitions.
	// Consumes input; NOT and IS NOT TRUE differ on SQL UNKNOWN.

	// Atomically partition one conjunction and populate its two predicate plus
	// four dependency-vector outputs. Returns false for mixed three-domain atoms
	// or when no genuine external dependency exists.
	BOOL FMaterializePredicateDomainSplit(const CDSLConstraint *pcon,
									   const CDSLModel *pmodel,
									   ULONG ulDepth) const;

	// Takes ownership and returns the cached vector borrowed by column consumers.
	CColRefArray *PdrgpcrCacheColumns(const CDSLSymbol *symbol, CColRefArray *columns) const;
	CColRefArray *PdrgpcrFromColumnConstraint(const CDSLConstraint *constraint,
		const CDSLSymbol *symbol, const CDSLModel *model, ULONG depth) const;
	// On a missing vector, implicit is true only for an undeclared target slot.
	CColRefArray *PdrgpcrResolveCols(const CDSLSymbol *psym,
									 const CDSLModel *pmodel,
									 ULONG ulDepth = 0, BOOL *implicit = nullptr) const;

	// Consumes the constructed group and derives declared metadata from its actual input.
	CExpression *PexprApplyMinimalGrouping(const CDSLSymbol *attrs,
		const CDSLSymbol *schema, CExpression *group) const;

	// Resolve an expression-list symbol to an owned CScalarProjectList. Besides
	// direct/ExprListEq bindings, target symbols may be defined by ExprConcat and
	// are
	// evaluated lazily from their source operands.
	CExpression *PexprResolveExpr(const CDSLSymbol *psym,
								 const CDSLModel *pmodel,
								 ULONG ulDepth = 0, BOOL setList = false) const;

	CExpression *PexprBuildNulls(const CDSLSymbol *symbol, CColRefArray *columns,
								 const CDSLSymbol *outputAttrs = nullptr) const;

	CExpression *PexprLegacyFilterPredicate(const CDSLOp *filter, const CDSLModel *model) const;
	CExpression *PexprBuildFilterPredicate(const CDSLOp *filter, const CDSLModel *model,
										   const CColRefSet *local) const;
	CExpression *PexprBuildFilterCarrier(const CDSLOp *popFilter,
									 const CDSLModel *pmodel,
									 CExpression *pexprOuter) const;

	// recursively build the target subtree rooted at pop, reading bindings from
	// pmodel (resolving target symbols through the alias map). Returns NULL if a
	// needed binding is missing or the operator kind is not yet supported.
	CExpression *PexprBuild(const CDSLOp *pop, const CDSLModel *pmodel) const;
	CExpression *PexprBuildBind(const CDSLOp *pop, const CDSLModel *pmodel) const;

	CColRefArray *PdrgpcrFreshenSetOpChild(const CDSLOp *slot, CExpression *&child,
									      CColRefArray *input) const;
	CColRef *PcrCopyOutput(const CDSLOp *slot, CColRef *column, UlongToColRefMap *mapping) const;
	CColRefArray *PdrgpcrCopyOutputs(const CDSLOp *slot, CColRefArray *cols,
							      UlongToColRefMap *mapping) const;
	// Input<t>: the bound subtree (AddRef'd), copied for repeated occurrences.
	CExpression *PexprBuildInput(const CDSLOp *pop,
								 const CDSLModel *pmodel) const;

	// Empty<t>: build a zero-row ConstTableGet with the output columns of the
	// resolved table/subtree binding.
	CExpression *PexprBuildEmpty(const CDSLOp *pop,
								 const CDSLModel *pmodel) const;

	// Map one source CColRef through the target template/built-expression pair.
	// Besides direct Input copies, this follows every matched SetOp's ordered
	// output-to-input correspondence. This is the shared positional adapter used
	// by predicate rebinding and newly constructed SetOp input maps.
	CColRef *PcrMapToTarget(const CDSLOp *popTarget,
						   CExpression *pexprTarget,
						   CColRef *pcrSource,
						   const CDSLModel *pmodel,
						   ULONG before = gpos::ulong_max) const;
	// The caller owns one reference. Unchanged maps retain the original vector.
	CColRefArray *PdrgpcrMapToTarget(const CDSLOp *popTarget,
									CExpression *pexprTarget,
									CColRefArray *pdrgpcrSource,
									const CDSLModel *pmodel) const;

	// Remap an exact source predicate over a rebuilt binary target. Every used
	// column must be supplied by one target child or the explicit parameter scope.
	CExpression *PexprRemapPredicateToChildren(
		const CDSLOp *popLeft, CExpression *pexprLeft,
		const CDSLOp *popRight, CExpression *pexprRight,
		CExpression *pexprSourcePred, const CDSLModel *pmodel,
		const CColRefSet *parameters = nullptr) const;

	// Flatten a target Filter chain into one Select whose conjunction contains
	// each target predicate plus matcher residuals exactly once.
	CExpression *PexprBuildLegacyFilter(const CDSLOp *pop, const CDSLModel *pmodel) const;
	CExpression *PexprBuildFilter(const CDSLOp *pop,
								  const CDSLModel *pmodel) const;

	// Join keys keep the source comparisons whenever they are available.
	CExpression *PexprJoinKeys(const CDSLOp *pop, const CDSLModel *model) const;
	BOOL FJoinScopes(const CDSLOp *pop, const CDSLModel *model, CExpression *left,
					 CExpression *right, CExpression *predicate, ULONG offset) const;
	CExpression *PexprBuildJoin(const CDSLOp *pop, const CDSLModel *model) const;

	// A missing predicate denotes a zero-slot Apply. Consumes both inputs and ON.
	CExpression *PexprBuildApply(const CDSLOp *pop, const CDSLModel *model,
								  CExpression *left, CExpression *right, CExpression *on) const;
	BOOL FApplyCarrier(const CDSLOp *pop, const CDSLModel *model, const CExpression *left,
					  const CExpression *right, CExpression **carrier) const;
	COperator *PopRemapApply(const CDSLOp *pop, const CDSLModel *model, CExpression *carrier,
							  CExpression *left, CExpression *right, CExpression *predicate) const;

	// Proj<a s>: Project(child, project-list). Rebuilds the SOURCE-matched list
	// over the target child, remapping source attrs to the target attrs while
	// preserving the project element output/schema columns.
	CExpression *PexprBuildProj(const CDSLOp *pop,
								const CDSLModel *pmodel, BOOL joinInput = false) const;

	struct SProjection;
	CExpression *PexprBuildTypedProj(const SProjection &p,
		const CDSLModel *model, CExpression *child) const;
	CExpression *PexprBuildDistinctProj(const SProjection &p,
		const CDSLModel *model, CExpression *child) const;
	CExpression *PexprRebindProjection(const SProjection &p,
		const CDSLModel *model, CExpression *child) const;

	// Compute<e a s>: rebuild an exact ORCA ComputeScalar/LET node from the
	// captured expression list. The child keeps all of its columns; <a> names
	// expression dependencies and <s> the newly-defined columns.
	CExpression *PexprBuildCompute(const CDSLOp *pop,
								 const CDSLModel *pmodel) const;

	// Borrow all inputs; preserve local/outer column ownership when composing
	// captured lists. Construction safety only, not a transport certificate.
	BOOL FProjectListScope(const CDSLSymbol *psymExpr, const CDSLModel *pmodel,
		CExpression *pexprList, CExpression *pexprChild,
		const CColRefArray *pdrgpcrAttrs, const CColRefArray *pdrgpcrSchema) const;

	CExpression *PexprDropAggregateDistinct(CExpression *aggregate) const;

	// Rebuild a Global CLogicalGbAgg for corpus Agg<a a f s p> or the extended
	// Agg<a a a f s p>. The corpus form infers aggregate outputs from schema minus
	// grouping columns. A non-TRUE HAVING is Select(GbAgg, predicate).
	CExpression *PexprBuildAgg(const CDSLOp *pop,
							   const CDSLModel *pmodel) const;

	// Typed EXISTS and IN preserve their scalar predicates. Only the legacy
	// forms normalize an existential input or infer a membership carrier.
	CExpression *PexprBuildExists(const CDSLOp *pop, const CDSLModel *model) const;
	CExpression *PexprBuildInSub(const CDSLOp *pop, const CDSLModel *model) const;
	CExpression *PexprBuildLegacyExists(const CDSLOp *pop, const CDSLModel *model) const;
	CExpression *PexprBuildLegacyInSub(const CDSLOp *pop, const CDSLModel *model) const;
	BOOL FVerifyLegacyInSub(const CDSLOp *pop, const CDSLModel *model, CExpression *outer,
							CExpression *inner, CExpression *predicate) const;

	// Any/All<p a>(outer,inner): rebuild a quantified Apply from the exact
	// comparison predicate. ALL uses ORCA's inverse-witness predicate internally.
	CExpression *PexprBuildQuantified(const CDSLOp *pop,
									 const CDSLModel *pmodel) const;

	// Union/Union*: rebuild a binary logical set-op while preserving the
	// source match's ordered output-to-input column mapping. Target TableEq /
	// SchemaEq aliases may reorder the two branches.
	CExpression *PexprBuildUnion(const CDSLOp *pop,
								 const CDSLModel *pmodel) const;

	// Sort is represented as a count-less CLogicalLimit. Limit consumes a
	// directly nested Sort and fuses both into one CLogicalLimit, mirroring the
	// query translator's ORDER BY + LIMIT representation.
	CExpression *PexprBuildSort(const CDSLOp *pop,
								const CDSLModel *pmodel) const;
	CExpression *PexprBuildLimit(const CDSLOp *pop,
								 const CDSLModel *pmodel) const;
	CExpression *PexprBuildWindow(const CDSLOp *pop,
								   const CDSLModel *pmodel) const;
	CExpression *PexprBuildRowNumber(const CDSLOp *pop,
								  const CDSLModel *pmodel) const;

	// AssertMaxOneRow(child): ORCA's canonical executable implementation of
	// the scalar-subquery cardinality contract.
	CExpression *PexprBuildAssertMaxOneRow(const CDSLOp *pop,
									 const CDSLModel *pmodel) const;
	COrderSpec *PosBuildSort(const CDSLOp *pop,
							 const CDSLModel *pmodel,
							 CExpression *pexprChild) const;

public:
	CDSLInstantiator(const CDSLInstantiator &) = delete;

	explicit CDSLInstantiator(CMemoryPool *mp, const CGroupExpression *origin = nullptr);

	CDSLInstantiator(CMemoryPool *mp, const CDSLModel &model) : CDSLInstantiator(mp)
	{
		m_constraint_model = &model;
	}

	~CDSLInstantiator();

	// Resolve a scalar/list binding for constraint checking using the same aliases and
	// definitions as target construction. Caller owns the result; no model writes.
	CExpression *PexprInstantiateBinding(const CDSLRule *prule,
										 const CDSLSymbol *psym,
										 const CDSLModel *pmodel);

	// Resolve observations first. The checker publishes outputs after its guard.
	BOOL FResolveConstraintInputs(const CDSLRule *rule, const CDSLConstraint *constraint,
								  CDSLModel *model);
	BOOL FPublishConstraintOutputs(const CDSLConstraint *constraint, CDSLModel *model);

	static CExpression *PexprGroupedBind(CMemoryPool *mp, const CDSLRule *rule,
		CExpression *target);

	// build the rule's target expression; NULL if instantiation is not possible
	// (missing binding, unsupported operator). Caller owns the returned ref.
	CExpression *PexprInstantiate(
		const CDSLRule *prule, const CDSLModel *pmodel,
		CDSLTargetInputOriginArray *inputOrigins = nullptr,
		CDSLPendingCTEs *pending = nullptr);
};
}  // namespace gpopt

#endif	// !GPOPT_CDSLInstantiator_H
