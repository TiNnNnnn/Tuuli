#!/usr/bin/env python3
"""Self-tests for the redacted WeTune/pgORCA differential framework."""

from __future__ import annotations

import ml_orca_test_support
import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import MagicMock, patch

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))


class ReplacementProtocolTest(unittest.TestCase):
    def test_final_memo_bounds_include_every_reachable_parent(self):
        from memo_scope import memo_frame_columns
        from copy import deepcopy

        rule = "cap"
        columns = [{"id": i, "type": "0.23.1.0", "typmod": -1} for i in (1, 2)]
        records = [{"kind": "memo_summary", "stage": 0, "groups": 5,
                    "duplicate_groups": 0, "group_expressions": 7},
                   {"kind": "rule_candidate_outcome", "status": "memo_inserted", "rule_hash": rule,
                    "candidate_sequence": 1, "group": 1, "group_expression": 1, "experiment": "e"},
                   {"kind": "rule_candidate", "sequence": 1, "placement": "cbo", "rule_hash": rule,
                    "group": 1, "group_expression": 0, "experiment": "e"}]
        for g, (output, alts) in enumerate([
                ([], [("CLogicalLeftOuterJoin", [2, 1, 4]), ("CLogicalRightOuterJoin", [1, 3, 4])]),
                ([], [("CLogicalGet", []), ("CLogicalGet", [])]),
                ([columns[0]], [("CLogicalGet", [])]), ([columns[1]], [("CLogicalGet", [])]),
                (None, [("CScalarConst", [])])]):
            records.append({"kind": "memo_scope_group", "stage": 0, "group": g, "root": g == 0,
                            "output": output, "physical": 0, "alternatives": [
                                {"id": i, "operator": op, "children": children}
                                for i, (op, children) in enumerate(alts)]})
            records.extend({"kind": "memo_alternative", "stage": 0, "group": g,
                            "group_expression": i, "operator": op}
                           for i, (op, _) in enumerate(alts) if op.startswith("CLogical"))
        self.assertEqual(memo_frame_columns(records, rule, 1), columns)
        from memo_scope import memo_output_columns
        ports = deepcopy(records)
        group = next(r for r in ports if r["kind"] == "memo_scope_group" and r["group"] == 1)
        group["output"] = columns[:1]
        def snapshot(fields):
            return {"nodes": [{"path": "r", "orca_operator": "CLogicalGet", "column_facts": {"output": fields}}]}
        occurrence = {"rule_hash": rule, "candidate_sequence": 1,
                      "snapshot": snapshot(columns), "target_snapshot": snapshot(columns[:1])}
        self.assertEqual(memo_output_columns(ports, occurrence, "e"), columns[:1])
        with self.assertRaisesRegex(ValueError, "no inserted"):
            memo_output_columns(ports, occurrence, "other")
        for wrong in ([], [columns[1]], [{**columns[0], "typmod": 42}],
                      [{**columns[0], "type": "0.20.1.0"}], columns[:1] * 2):
            with self.assertRaises(ValueError):
                memo_output_columns(ports, {**occurrence, "target_snapshot": snapshot(wrong)}, "e")
        # One path through a set contributes no row; the other path still crosses a join.
        mixed = deepcopy(records)
        root = next(r for r in mixed if r["kind"] == "memo_scope_group" and r["root"])
        root["alternatives"][0].update(operator="CLogicalUnionAll", children=[2, 3, 1])
        next(r for r in mixed if r["kind"] == "memo_alternative" and r["group"] == 0
             and r["group_expression"] == 0)["operator"] = "CLogicalUnionAll"
        self.assertEqual(memo_frame_columns(mixed, rule), columns[1:])
        with self.assertRaisesRegex(ValueError, "different frame"):
            memo_frame_columns(mixed, rule, require_root_frame=True)
        root["alternatives"][0]["children"][0] = 4
        with self.assertRaisesRegex(ValueError, "invalid SetOp operands"):
            memo_frame_columns(mixed, rule)
        empty_siblings = deepcopy(records)
        for record in empty_siblings:
            if record["kind"] == "memo_scope_group" and record["group"] in (2, 3):
                record["output"] = []
        self.assertEqual(memo_frame_columns(empty_siblings, rule), [])
        with self.assertRaisesRegex(ValueError, "different frame"):
            memo_frame_columns(empty_siblings, rule, require_root_frame=True)
        merged = deepcopy(records)
        merged[0].update(groups=6, duplicate_groups=1)
        self.assertEqual(memo_frame_columns(merged, rule, 1), columns)
        merged[0]["group_expressions"] += 1
        with self.assertRaisesRegex(ValueError, "inventory"):
            memo_frame_columns(merged, rule)
        with self.assertRaisesRegex(ValueError, "no inserted"):
            memo_frame_columns(records, rule, 2)
        with self.assertRaisesRegex(ValueError, "inventory"):
            memo_frame_columns(records[:-1], rule)
        # A second route through a scalar subquery cannot silently disappear.
        hidden = deepcopy(records)
        scalar = hidden[-1]["alternatives"][0]
        scalar.update(operator="CScalarSubquery", children=[1])
        with self.assertRaisesRegex(ValueError, "unsupported enclosing"):
            memo_frame_columns(hidden, rule)
        cte = deepcopy(records)
        consumer = "CLogicalCTEConsumer"
        producer = "CLogicalCTEProducer"
        for r in cte:
            if r.get("group") == 2 and r["kind"] in ("memo_alternative", "memo_scope_group"):
                (r if "operator" in r else r["alternatives"][0])["operator"] = consumer
        with self.assertRaisesRegex(ValueError, "CTE binding"):
            memo_frame_columns(cte, rule)
        next(r for r in cte if r["kind"] == "memo_scope_group" and r["group"] == 2)["alternatives"][0]["cte_id"] = 7
        with self.assertRaisesRegex(ValueError, "no producer"):
            memo_frame_columns(cte, rule)
        # The consumer on the other join arm can enter its definition. Its
        # enclosing scope matters only if that definition can reach our group.
        definition = {"id": 0, "operator": producer, "cte_id": 7, "children": [3]}
        cte += [{"kind": "memo_scope_group", "group": 5, "root": False, "stage": 0, "output": [],
                 "physical": 0, "alternatives": [definition]},
                {"kind": "memo_alternative", "group": 5, "group_expression": 0, "stage": 0, "operator": producer}]
        cte[0].update(groups=6, group_expressions=8)
        self.assertEqual(memo_frame_columns(cte, rule), columns)
        definition["children"] = [1]
        with self.assertRaisesRegex(ValueError, producer):
            memo_frame_columns(cte, rule)

    def test_maintained_e2e_policy_fixtures_exist(self):
        from run_e2e_cases import policy_setting
        libraries = [(SCRIPT_DIR / 'e2e/expect', SCRIPT_DIR / 'rules')]
        libraries.extend((suite / 'expect', suite)
                         for suite in (SCRIPT_DIR / 'e2e/suites').iterdir()
                         if suite.is_dir())
        for expectations, policies in libraries:
            for path in expectations.glob('*.expect'):
                expected = json.loads(path.read_text())
                for state in [*expected.get('plans', []), expected.get('rows', {})]:
                    with self.subTest(fixture=path, state=state.get('name', 'rows')):
                        policy_setting(SimpleNamespace(policy_dir=policies), state)

    def test_standalone_e2e_and_ml_reader_share_the_contract(self):
        from ml_orca.common import replacement_contract
        self.assertEqual((SCRIPT_DIR / 'replacement_contract.py').read_bytes(),
                         Path(replacement_contract.__file__).read_bytes())

from test_planning_time import PlanningTimeTest
from ml_orca.tests.test_rule_policy_encoding import EncodingTest
from ml_orca.tests.test_rule_policy_model import SequenceEncoderTest
from ml_orca.tests.test_rule_tree_model import RuleTreeLayoutTest, RuleTreeModelTest
from ml_orca.tests.test_rule_history_encoding import RuleHistoryEncodingTest, RuleHistoryModelTest
from ml_orca.tests.test_query_policy_encoding import QueryEncodingTest
from ml_orca.tests.test_group_expression_encoding import GroupExpressionEncodingTest
from ml_orca.tests.test_context_fragments import ContextFragmentsTest

from ml_orca.data.build_reference_manifest import build_manifest
from ml_orca.graph.expand_rule_neighborhoods import propose as propose_rule_neighborhoods
from ml_orca.data.instantiate_query_workload import (
    instantiate, instantiate_relations, write_relation_workload,
    write_workload as write_parameter_workload,
)
from ml_orca.experiments.generate_stats_sweep import discovery_targets, geometric_factors, sweep_points, write_sweep, sampled_input_target, write_cohort_sweeps
from ml_orca.experiments.plot_stats_sweep import measured_points, timing_points
from ml_orca.trace.profile_rule_candidates import (candidate_evidence, STAGES, binding_shape_features, cohort_candidate_evidence,
                                     family_design_weights, injection_order, sweep_candidate_evidence, cbo_contribution,
                                     parameter_candidate_evidence, candidate_state, state_coverage, cost_evidence,
                                     cost_lifecycle_evidence, search_check_evidence, search_contribution, target_root_costs,
                                     target_generated_costs, observed_rule_edges, binding_origin_evidence, post_search_evidence)
from ml_orca.experiments.profile_query_cohort import (build_cohort, cohort_results, query_features, rule_distribution,
                                  local_input_records, placement_evidence, incremental_cohort, stratified_cohort)
from ml_orca.collect.profile_corpus_attempts import select_cases, summarize_trace, coverage, export_workload, partition_history
from ml_orca.collect.run_workload_comparison import parse_args as parse_workload_args
from ml_orca.experiments.profile_rule_conditions import condition_bins, query_cells, aggregate_cells, rule_effects
from ml_orca.experiments.profile_rule_pair import paired_evidence
from ml_orca.experiments.profile_data_scale import scale_setups
from ml_orca.experiments.compare_rule_curves import model_check, transport_check, additive_response_check, clipped_affine_check, summarize as summarize_curve
from ml_orca.experiments.validate_local_cost_model import validate as validate_local_cost_model
from ml_orca.experiments.evaluate_rule_dimensions import (fit_dimensions, score_dimensions, pooled_cells,
                                      template_cells, validate as validate_dimensions)
from ml_orca.objectives.rule_dro import dkw_w1_radius, metric_bounds, cdf_metric_bounds, sample_budget, tv_shift_bounds
from ml_orca.experiments.calibrate_rule_dro import calibrate, validate_contract, contract_identity, audit_timing_input, bind_collection, timing_records
from ml_orca.experiments.export_rule_examples import render_example, decode_records as decode_rule_examples, summarize_examples
from ml_orca.trace.build_xform_replacement_inventory import (
    audit_memo_provenance,
    merge_inventory,
)
from ml_orca.trace.compare_rule_traces import compare, read_records
from ml_orca.data.import_wetune_workloads import postgres_schema, schema_catalog, translate_query
from ml_orca.graph.merge_rule_graph import merge_graph, read_trace_inputs, render_dot
from ml_orca.graph.render_rule_dependency_graph import graph_counts, query_edge_support
from ml_orca.trace.replacement_rule_classification import audit_rule_file, audit_rule_text
from ml_orca.collect.run_dphyper_stability import imported_cases, parse_dphyper_events, summarize
from native_checks import check_native_routes, native_rule_texts, native_server_abi
from native_routes import bind_source_captures, capture_config, draft_routes, source_route_occurrences
from run_e2e_cases import (
    run_sql as run_e2e_sql,
    actual_rows,
    actual_plan,
    bool_guc_setting,
    disabled_xform_settings,
    draft_replacement,
    experiment_setting,
    memo_provenance,
    produced_alternative,
    validate_replacement_matrix,
    semantic_xforms_from_audit,
    validate_execution_trace,
)
from ml_orca.collect.run_trace_corpus import (
    alignment_summary,
    failed_query_status,
    orca_fallback_reason,
    parameter_count,
    parse_args,
    read_manifest,
    reference_records,
    render_trace_query,
    rule_count,
    trace_metrics,
    validate_rule_ids,
)
from ml_orca.collect.run_workload_comparison import (
    artifact_snapshot,
    freeze_feature_graph,
    select_workload_queries,
    collect_cardinalities,
    collect_catalog_context,
    collect_policy_context,
    parse_comparison_policies,
    policy_experiment,
    all_mode_results,
    collect_postgres_oracle,
    annotate_input_stats_reference,
    load_input_stats_reference,
    distribution,
    dsl_observability,
    error_summary,
    experiment_distribution_summary,
    experiment_observations,
    experiment_run_status,
    explain_times,
    optimization_time,
    optimizer_name,
    plan_difference,
    profile_comparability,
    psql,
    run_profile_timing,
    run_mode,
    copy_result_summary,
    result_semantics,
    results_equal,
    produced_xforms,
    server_failure,
    settings,
    timing_summary,
    timing_plan,
    timing_schedule,
    trace_records,
    trace_kind_count,
    trace_settings,
    write_profile_policies,
)


class TraceFrameworkTest(unittest.TestCase):
    def test_clipped_affine_uses_training_active_branch_and_keeps_extrapolation(self) -> None:
        result = clipped_affine_check([1, 2, 4, 6], [0, 0, -2, -4], [3, 8], [-1, -6])
        self.assertTrue(result['identified'])
        self.assertEqual(result['threshold'], 2)
        self.assertEqual(result['predictions'], [-1, -6])
        self.assertEqual(result['mae'], 0)
        self.assertEqual(result['extrapolated'], [False, True])
        changed = clipped_affine_check([1, 2, 4, 6], [0, 0, -2, -4], [3, 8], [99, 99])
        self.assertEqual(changed['predictions'], result['predictions'])
        self.assertFalse(clipped_affine_check([1, 2, 3], [0, 0, 0], [4], [0])['identified'])
        with self.assertRaisesRegex(ValueError, 'positive'):
            clipped_affine_check([1, 2], [1, -1], [3], [-2])

    def test_joint_response_is_predicted_from_axes_not_fitted_to_it(self) -> None:
        xs = [[1, 1], [2, 1], [1, 2], [2, 2]]
        result = additive_response_check(xs, [1, 2, 2, 4], [1, 1])
        point, = result['joint_points']
        self.assertEqual(point['predicted'], 3)
        self.assertEqual(point['interaction_residual'], 1)
        self.assertEqual(result['mae'], 1)
        self.assertEqual(additive_response_check(xs, [1, 2, 2, 99], [1, 1])['joint_points'][0]['predicted'], 3)
        self.assertEqual(additive_response_check(xs, [2, 3, 3, 4], [1, 1])['mae'], 0)
        missing = additive_response_check([xs[0], xs[1], xs[3]], [1, 2, 4], [1, 1])
        self.assertEqual(missing['joint_points'][0]['missing_axes'], [[1, 2]])
        self.assertIsNone(missing['mae'])
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            additive_response_check(xs + [xs[0]], [1, 2, 2, 4, 1], [1, 1])
        with self.assertRaisesRegex(ValueError, 'finite'):
            additive_response_check(xs, [1, 2, 2, float('nan')], [1, 1])

    def test_workload_selection_cannot_silently_run_zero_queries(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            sql = root / "app" / "sql"
            sql.mkdir(parents=True)
            query = sql / "1.sql"
            query.write_text("SELECT 1")
            self.assertEqual(select_workload_queries(root, ["app", "empty"], ["app/1"]),
                             {"app": [query], "empty": []})
            with self.assertRaisesRegex(ValueError, "no queries selected"):
                select_workload_queries(root, ["app"], ["1"])

    def test_artifact_snapshot_tracks_content_and_missing_files(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "engine.so"
            path.write_bytes(b"first")
            before = artifact_snapshot({"engine": path})
            self.assertEqual(before, artifact_snapshot({"engine": path}))
            self.assertEqual(before["engine"]["size"], 5)
            path.write_bytes(b"other")
            self.assertNotEqual(before, artifact_snapshot({"engine": path}))
            path.unlink()
            self.assertIn("error", artifact_snapshot({"engine": path})["engine"])

    def test_rule_neighborhoods_keep_bridges_and_nonadjacent_combinations(self) -> None:
        a, b, c = ('a' * 16, 'b' * 16, 'c' * 16)
        graph = {'nodes': [{'rule_hash': h} for h in (a, b, c)], 'edges': []}
        edges = [{'kind': 'rule_edge', 'engine': 'pgorca', 'scheduler': 'cbo',
                  'src_rule': u, 'dst_rule': v, 'target_path': 'r', 'relation': 'memo_consumes'}
                 for u, v in ((a, b), (b, c))]
        summary = {'dataset': 'w', 'runs': [
            {'case_id': 'q1', 'complete': True, 'attempted_rules': [a] * 100, 'edges': edges[:1]},
            {'case_id': 'q2', 'complete': False, 'attempted_rules': [a], 'edges': edges[1:]}]}
        result = propose_rule_neighborhoods(graph, [summary], hotspots=1, max_hops=2)
        self.assertEqual(result['hotspots'], [a])
        self.assertEqual(result['distance'], {a: 0, b: 1, c: 2})
        self.assertEqual(result['complete_queries'], 1)
        self.assertIn([a, c], result['layers'][2]['disabled_subsets'])
        self.assertIn([], result['layers'][0]['disabled_subsets'])
        self.assertEqual([x['policy_count_including_baseline'] for x in result['layers']], [2, 4, 8])
        self.assertEqual(graph['edges'], [])  # Original directed evidence is not mutated.
        limited = propose_rule_neighborhoods(graph, [summary], hotspots=1, max_hops=2, enumerate_limit=1)
        self.assertIsNone(limited['layers'][2]['disabled_subsets'])
        self.assertFalse(limited['layers'][2]['enumeration_complete'])
        with self.assertRaisesRegex(ValueError, 'duplicate discovery'):
            propose_rule_neighborhoods(graph, [summary, summary])
        graph['nodes'].pop()
        with self.assertRaises(ValueError):
            propose_rule_neighborhoods(graph, [summary])

    def test_rule_neighborhood_layers_are_nested_on_every_three_node_graph(self) -> None:
        import itertools
        rules = [letter * 16 for letter in 'abc']
        possible = list(itertools.permutations(rules, 2))
        summary = {'dataset': 'w', 'runs': [{'case_id': 'q', 'complete': True,
                                           'attempted_rules': rules[:2]}]}
        for bits in itertools.product((False, True), repeat=len(possible)):
            graph = {'nodes': [{'rule_hash': h} for h in rules], 'edges': [
                {'src_rule': u, 'dst_rule': v, 'evidence': 'static_template'}
                for use, (u, v) in zip(bits, possible) if use]}
            result = propose_rule_neighborhoods(graph, [summary], hotspots=2, max_hops=3)
            previous = set()
            for layer in result['layers']:
                policies = {tuple(s) for s in layer['disabled_subsets']}
                self.assertLessEqual(previous, policies)
                self.assertEqual(len(policies), 2 ** len(layer['rules']))
                previous = policies
            self.assertEqual(result['layers'][2]['rules'], result['layers'][3]['rules'])

    def test_execution_baseline_disables_only_audited_semantic_xforms(self) -> None:
        runtime = {"schema_version": 2, "totals": {
            "native_exploration_xforms": 3, "semantic_rewrite_xforms": 1}, "xforms": [
            {"name": "CXformInlineCTEConsumer", "category": "semantic_rewrite"},
            {"name": "CXformCTEAnchor2Sequence", "category": "implementation_property"},
            {"name": "CXformInnerJoinCommutativity", "category": "join_enumeration"}]}
        disabled = semantic_xforms_from_audit(runtime)
        self.assertEqual(disabled, ["CXformInlineCTEConsumer"])
        self.assertNotIn("CTEAnchor2Sequence", disabled_xform_settings({}, disabled))
        for invalid in (None, [], {}, {**runtime, "xforms": []},
                        {**runtime, "totals": {}}, {**runtime, "totals": None},
                        {**runtime, "xforms": [runtime["xforms"][0]] * 3},
                        {**runtime, "xforms": [{"name": "CXformBad", "category": "unknown"}]}):
            with self.assertRaises(ValueError):
                semantic_xforms_from_audit(invalid)
        validate_execution_trace("Optimizer: pg_orca\nXform: CXformCTEAnchor2Sequence\n", disabled)
        for output in ("Seq Scan", "Falling back to Postgres\nOptimizer: pg_orca",
                       "Optimizer: pg_orca\nXform: CXformInlineCTEConsumer\n"):
            with self.assertRaises(ValueError):
                validate_execution_trace(output, disabled)

    @patch.dict("os.environ", {"DSL_NATIVE_JOBS": "1"})  # The checker mock is local to this process.
    def test_e2e_timeout_fails_case_preserves_diagnostics_and_continues(self) -> None:
        from run_e2e_cases import canonical, main
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for child in ("sql", "expect"):
                (root / child).mkdir()
            expectation = {"plans": [{"name": "dsl-on"}]}
            for name in ("a_timeout", "b_success"):
                (root / "sql" / f"{name}.sql").write_text("SELECT 1", encoding="utf-8")
                (root / "expect" / f"{name}.expect").write_text(canonical(expectation), encoding="utf-8")
            args = SimpleNamespace(cases=None, sql_dir=root / "sql", expect_dir=root / "expect",
                result_dir=root / "result", diff_dir=root / "diff", artifact_dir=root / "artifacts",
                disable_semantic_xforms=None, check_native_instances=False)
            error = subprocess.TimeoutExpired("psql", 60, output=b"partial trace", stderr=b"diagnostic")
            with patch("run_e2e_cases.parse_args", return_value=args), \
                 patch("run_e2e_cases.run_plan", side_effect=[error, ""]) as run, \
                 patch("builtins.print") as printer:
                self.assertEqual(main(), 1)
            self.assertEqual(run.call_count, 2)
            printer.assert_any_call("ok b_success", flush=True)
            self.assertEqual((root / "result/b_success.output").read_text(), canonical(expectation))
            self.assertTrue((root / "diff/a_timeout.diff").exists())
            self.assertFalse((root / "diff/b_success.diff").exists())
            self.assertIn("timed out after 60", (root / "result/a_timeout.output").read_text())
            self.assertEqual((root / "artifacts/a_timeout.timeout").read_text(),
                             "case step timed out after 60 seconds\npartial trace\ndiagnostic")
            (root / "expect/a_timeout.expect").write_text(
                (root / "result/a_timeout.output").read_text(), encoding="utf-8")
            args.cases = "a_timeout"
            with patch("run_e2e_cases.parse_args", return_value=args), \
                 patch("run_e2e_cases.run_plan", side_effect=error), patch("builtins.print"):
                self.assertEqual(main(), 1)  # Updating expected cannot bless a timeout.

            args.cases, args.check_native_instances = "b_success", True
            expectation["plans"][0]["native_receipt_fields"] = {"kernel_checked": True}
            (root / "expect/b_success.expect").write_text(canonical(expectation), encoding="utf-8")
            with patch("run_e2e_cases.parse_args", return_value=args), \
                 patch("run_e2e_cases.run_plan", return_value=""), \
                 patch("run_e2e_cases.check_native_routes", side_effect=error), patch("builtins.print"):
                self.assertEqual(main(), 1)  # A kernel timeout must retain its original failure.
            self.assertEqual((root / "result/b_success.output").read_text(), canonical(expectation))
            self.assertIn("timed out", (root / "artifacts/native-results.json").read_text())
            (root / "expect/b_success.expect").write_text(canonical({"plans": [{"name": "dsl-on"}]}))
            with patch("run_e2e_cases.parse_args", return_value=args), \
                 patch("run_e2e_cases.run_plan", return_value=""), \
                 patch("run_e2e_cases.check_native_routes", return_value=0), patch("builtins.print"), \
                 self.assertRaisesRegex(ValueError, "no expected source routes"):
                main()

    def test_native_batch_rejects_changed_plans_and_checks_the_rest(self):
        import native_batch
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            batch = {name: native_batch.capture({}, "original") for name in ("a", "b")}
            (root / "a.plan").write_text("changed")
            (root / "b.plan").write_text("original")
            check = MagicMock(return_value=2)
            with patch("builtins.print"):
                self.assertFalse(native_batch.verify(root, batch, check))
            check.assert_called_once_with({}, "original", root / "b.native-instances")
            results = json.loads((root / "native-results.json").read_text())
            self.assertIn("changed", results["a"]["error"])
            self.assertEqual(results["b"]["checked"], 2)

    def test_native_partial_replay_isolated_from_full_acceptance(self):
        import native_batch
        with tempfile.TemporaryDirectory() as directory, patch("builtins.print"):
            root = Path(directory)
            batch = {k: native_batch.capture({}, k) for k in ("one.on", "two.on", "two.off")}
            for name in batch:
                (root / f"{name}.plan").write_text(name)
            report = root / "native-results.json"
            full = {k: {"checked": int(k != "two.on")} for k in batch}
            report.write_text(json.dumps(full))
            check = MagicMock(return_value=1)
            self.assertTrue(native_batch.verify(root, batch, check, failed=True))
            check.assert_called_once_with({}, "two.on", root / "replay/two.on.native-instances")
            self.assertTrue(native_batch.verify(root, batch, check, pattern="two"))
            partial = json.loads((root / "replay/native-results.json").read_text())
            self.assertEqual(set(partial), {"two.on", "two.off"})
            self.assertEqual(json.loads(report.read_text()), full)
            with self.assertRaises(ValueError):
                native_batch.verify(root, batch, check, pattern="unknown*")
            with self.assertRaises(ValueError):
                native_batch.verify(root, {"one.on": batch["one.on"]}, check, failed=True)

    def test_e2e_expected_sqlstate_rejects_success_and_other_failures(self) -> None:
        args = SimpleNamespace(psql="psql", host="socket", port="1")
        for code, output, accepted in (
            (1, "ERROR:  21000\n", True),
            (0, "", False),
            (1, "ERROR:  XX000\n", False),
            (2, "server closed the connection unexpectedly", False),
            (1, "Failed assertion: invalid column\nERROR:  21000\n", False),
        ):
            for tuples_only in (False, True):
                with self.subTest(code=code, output=output, tuples_only=tuples_only), patch(
                    "run_e2e_cases.subprocess.run",
                    return_value=SimpleNamespace(
                        returncode=code, stdout="" if tuples_only else output,
                        stderr=output if tuples_only else None),
                ):
                    if accepted:
                        self.assertEqual(run_e2e_sql(args, "SELECT 1", tuples_only,
                                                    error_sqlstate="21000"),
                                         "SQLSTATE 21000")
                    else:
                        with self.assertRaises(RuntimeError):
                            run_e2e_sql(args, "SELECT 1", tuples_only, error_sqlstate="21000")
        with self.assertRaises(ValueError):
            run_e2e_sql(args, "SELECT 1", error_sqlstate=".*")

    def test_e2e_copy_preserves_trailing_null_rows(self) -> None:
        args = SimpleNamespace(psql="psql", host="socket", port="1",
                               policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        for output, rows in (("", []), ("\n", [""]), ("\n\n", ["", ""]),
                             ("1\n\n", ["1", ""]), ('""\n', ['""'])):
            with self.subTest(output=output), patch(
                "run_e2e_cases.subprocess.run",
                return_value=SimpleNamespace(returncode=0, stdout=output, stderr="LOG: harmless diagnostic\n"),
            ):
                result = actual_rows(args, "SELECT NULL", {"off_output": rows})
                for state in ("output", "postgres_output", "off_output"):
                    self.assertEqual(rows, result[state])

    def test_e2e_rejects_assertion_hidden_by_planner_fallback(self) -> None:
        args = SimpleNamespace(psql="psql", host="socket", port="1")
        for tuples_only in (False, True):
            with self.subTest(tuples_only=tuples_only), patch(
                "run_e2e_cases.subprocess.run", return_value=SimpleNamespace(
                    returncode=0,
                    stdout="1\n" if tuples_only else 'ERROR,"Failed assertion: invalid column\nSeq Scan',
                    stderr='ERROR,"Failed assertion: invalid column\n' if tuples_only else None,
                )
            ):
                with self.assertRaisesRegex(RuntimeError, "Failed assertion"):
                    run_e2e_sql(args, "SELECT 1", tuples_only=tuples_only)
        with patch("run_e2e_cases.subprocess.run", return_value=SimpleNamespace(
            returncode=0, stdout="Failed assertion: this is a row value\n", stderr=""
        )):
            self.assertEqual(run_e2e_sql(args, "SELECT text", tuples_only=True),
                             "Failed assertion: this is a row value\n")

    def test_e2e_result_rows_honor_dsl_switch(self) -> None:
        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        for expected in ({}, {"dsl": True}, {"dsl": False}):
            with self.subTest(expected=expected), patch(
                "run_e2e_cases.run_sql", return_value="1\n"
            ) as run:
                result = actual_rows(args, "SELECT 1", expected)
            enabled = "on" if expected.get("dsl", True) else "off"
            self.assertIn(f"SET pg_orca.enable_dsl_rule={enabled};",
                          run.call_args_list[0].args[1])
            self.assertIn("SET client_min_messages=log;", run.call_args_list[0].args[1])
            self.assertEqual(result.get("dsl"), expected.get("dsl"))
            self.assertIn("SET pg_orca.enable_orca=off;", run.call_args_list[1].args[1])
            self.assertEqual(result["output"], result["postgres_output"])

    def test_e2e_plan_rows_use_each_states_settings_and_keep_actual_output(self) -> None:
        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        plans = [
            {"name": "native", "dsl": False},
            {"name": "shadow", "assert_maxonerow": "default"},
            {"name": "negative", "dsl": False, "disable_xforms": ["CXformCollapseProject"]},
            {"name": "replacement", "disable_xforms": ["CXformCollapseProject"]},
        ]
        expected = {"disable_xforms": ["CXformCollapseProject"], "off_output": ["1"],
                    "plan_outputs": {plan["name"]: ["1"] for plan in plans}}
        with patch("run_e2e_cases.run_sql", side_effect=["1\n"] * 6 + ["2\n"]) as run:
            actual = actual_rows(args, "SELECT 1;", expected, plans)
        # Preserve a mismatch for the golden diff; never copy expected rows.
        self.assertEqual(actual["plan_outputs"]["replacement"], ["2"])
        self.assertEqual(actual["plan_outputs"]["native"], ["1"])
        for plan, call in zip(plans, run.call_args_list[3:]):
            sql = call.args[1]
            enabled = "on" if plan.get("dsl", True) else "off"
            self.assertIn(f"SET pg_orca.enable_dsl_rule={enabled};", sql)
            self.assertEqual("disable_xform('CXformCollapseProject')" in sql,
                             plan["name"] in {"negative", "replacement"})
            self.assertIn("COPY (SELECT 1) TO STDOUT", sql)
        self.assertIn("RESET pg_orca.enable_assert_maxonerow;", run.call_args_list[4].args[1])
        for invalid in ([], {}, {"unknown": []}, {"native": "1"}, {"native": [1]}):
            with self.subTest(invalid=invalid), patch("run_e2e_cases.run_sql") as run:
                with self.assertRaises(ValueError):
                    actual_rows(args, "SELECT 1", {"plan_outputs": invalid}, plans)
                run.assert_not_called()

    def test_e2e_traces_go_to_the_client_without_a_second_server_copy(self) -> None:
        from run_e2e_cases import run_plan

        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        for plan in ({}, {"trace": True, "xform_trace": False}, {"xform_trace": True}):
            with self.subTest(plan=plan), patch("run_e2e_cases.run_sql") as run:
                run_plan(args, "SELECT 1", plan)
                sql = run.call_args.args[1]
                self.assertIn("SET client_min_messages=log;", sql)
                self.assertEqual("SET log_min_messages=fatal;" in sql, bool(plan))

    def test_e2e_dphyper_does_not_implicitly_enable_shadow(self) -> None:
        from run_e2e_cases import run_plan

        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        with patch("run_e2e_cases.run_sql", return_value="1") as run:
            run_plan(args, "SELECT 1", {"dphyper": True})
            actual_rows(args, "SELECT 1", {"dphyper": True})
        for call in run.call_args_list[:2]:
            self.assertIn("SET pg_orca.enable_dphyper=on;", call.args[1])
            self.assertIn("SET pg_orca.dphyper_shadow=off;", call.args[1])

    def test_e2e_verbose_exposes_actual_projection_without_enabling_analyze(self) -> None:
        from run_e2e_cases import run_plan

        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        for plan, options in (({}, "COSTS OFF"), ({"verbose": True}, "COSTS OFF, VERBOSE")):
            with self.subTest(plan=plan), patch("run_e2e_cases.run_sql", return_value="") as run:
                run_plan(args, "SELECT 1", plan)
            self.assertIn(f"EXPLAIN ({options}) SELECT 1", run.call_args.args[1])
            self.assertNotIn("ANALYZE", run.call_args.args[1])
            self.assertEqual(actual_plan(plan, ""), plan)

    def test_e2e_outer_join_reduction_applies_to_plans_and_both_dsl_states(self) -> None:
        from run_e2e_cases import run_plan

        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        for plan, setting in (({}, "on"), ({"outer_join_reduction": False}, "off"),
                              ({"outer_join_reduction": "default"}, None)):
            with self.subTest(plan=plan), patch("run_e2e_cases.run_sql", return_value="1\n") as run:
                run_plan(args, "SELECT 1", plan)
                rows = actual_rows(args, "SELECT 1", {**plan, "off_output": ["1"]})
            expected = (f"SET pg_orca.enable_outer_join_to_inner_join={setting};" if setting
                        else "RESET pg_orca.enable_outer_join_to_inner_join;")
            for call in (run.call_args_list[0], run.call_args_list[1], run.call_args_list[3]):
                self.assertIn(expected, call.args[1])
            self.assertEqual(actual_plan(plan, ""), plan)
            for key, value in plan.items():
                self.assertEqual(rows[key], value)

    def test_e2e_native_execution_capture_is_opt_in(self) -> None:
        from run_e2e_cases import run_plan

        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        for plan, setting in (({}, "off"), ({"debug_plan": True}, "on")):
            with self.subTest(plan=plan), patch("run_e2e_cases.run_sql", return_value="") as run:
                run_plan(args, "SELECT 1", plan)
            self.assertEqual(actual_plan(plan, ""), plan)
            self.assertIn(f"SET debug_print_plan={setting};", run.call_args.args[1])
            self.assertIn("EXPLAIN (COSTS OFF) SELECT 1", run.call_args.args[1])
            self.assertNotIn("ANALYZE", run.call_args.args[1])

    def test_e2e_optional_off_rows_keep_other_optimizer_settings(self) -> None:
        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        for output, expected in (("1\n", {"off_output": []}),
                                 ("SQLSTATE 22012", {"off_output": [], "error_sqlstate": "22012"})):
            with self.subTest(expected=expected), patch(
                "run_e2e_cases.run_sql", return_value=output
            ) as run:
                result = actual_rows(args, "SELECT v FROM t", {**expected, "dphyper": True})
            on_sql, pg_sql, off_sql = [call.args[1] for call in run.call_args_list]
            self.assertIn("SET pg_orca.enable_orca=off;", pg_sql)
            self.assertEqual(on_sql.replace("SET pg_orca.enable_dsl_rule=on;",
                                           "SET pg_orca.enable_dsl_rule=off;", 1), off_sql)
            self.assertEqual(result["output"], result["off_output"])
            self.assertEqual(run.call_args_list[2].kwargs["error_sqlstate"], expected.get("error_sqlstate"))

    def test_e2e_result_rows_use_the_requested_cardinality_experiment(self) -> None:
        args = SimpleNamespace(policy_dir=SCRIPT_DIR / "rules", disable_xform=[])
        expected = {"stats_experiment": "stats_noop_experiment.yaml"}
        with patch("run_e2e_cases.run_sql", return_value="410\n") as run:
            result = actual_rows(args, "SELECT COUNT(*) FROM sample", expected)
        self.assertEqual(result["stats_experiment"], expected["stats_experiment"])
        dsl_sql = run.call_args_list[0].args[1]
        self.assertIn("SET pg_orca.dsl_stats_experiment_path=", dsl_sql)
        self.assertIn("stats_noop_experiment.yaml", dsl_sql)
        self.assertNotIn("dsl_stats_experiment_path", run.call_args_list[1].args[1])
        self.assertEqual(result["output"], result["postgres_output"])

    def test_edge_must_reach_the_candidate_selected_by_its_source_and_target(self) -> None:
        route = {"rule_hash": "consumer", "operators": ["Join"], "target_operators": ["Filter"]}
        edge = {"src_rule": "producer", "dst_rule": "consumer", "to_captured_candidate": True}
        expected = {"rule_edges": [edge], "rule_source_routes": [route]}
        producer = {"kind": "rule_candidate", "rule_hash": "producer", "sequence": 7, "status": "ready_cbo"}
        captures = [dict(route, candidate_sequence=11),
                    dict(route, target_operators=["Other"], candidate_sequence=12)]
        for src, dst, matches in ((7, 11, True), (7, 12, False), (6, 11, False)):
            observed = {"kind": "rule_edge", "src_rule": "producer", "src_candidate_sequence": src,
                        "dst_rule": "consumer", "dst_candidate_sequence": dst}
            with self.subTest(src=src, dst=dst), patch(
                    "ml_orca.collect.run_workload_comparison.trace_records", return_value=[producer, observed]
            ), patch("native_routes.source_route_occurrences", return_value=captures):
                result = actual_plan(expected, "trace")
                self.assertEqual(result["rule_edges"], [edge] if matches else [])
                self.assertEqual(result["rule_source_routes"], [route])

    def test_e2e_plan_slice_requires_a_unique_decoded_context(self) -> None:
        expected = {"plan_slice": {"status": "ok", "source_template": "Filter<Not(p1) a0>(Input<t0>)"}}
        row = {"kind": "candidate_context", "field": "query_input_context",
               "value": {"input_context": expected}}
        with patch("ml_orca.collect.run_workload_comparison.trace_records", return_value=[row]):
            self.assertEqual(actual_plan(expected, "chunked trace"), expected)
        for records in ([], [row, row]):
            with patch("ml_orca.collect.run_workload_comparison.trace_records", return_value=records):
                with self.assertRaises(ValueError):
                    actual_plan(expected, "invalid trace")

    def test_e2e_source_bindings_check_identity_and_reject_ambiguous_snapshots(self) -> None:
        pattern = {"symbol": "s0", "kind": "s", "bound": True,
                   "columns": [{"id": 2, "type": "int4", "typmod": -1},
                               {"id": 1, "type": "int4", "typmod": -1}]}
        expected = {"source_binding_matches": [pattern]}
        def records(symbols):
            return [{"kind": "candidate_context", "field": "query_input_context",
                     "value": {"input_context": {"plan_slice": {"status": "ok",
                         "source_bindings": {"scope": "matched_source_symbols",
                                             "symbols": symbols}}}}}]
        for symbols, matched in (([pattern], [pattern]),
                                 ([{**pattern, "columns": pattern["columns"][::-1]}], []),
                                 ([{**pattern, "bound": False}], []), ([], [])):
            with self.subTest(symbols=symbols), patch(
                "ml_orca.collect.run_workload_comparison.trace_records", return_value=records(symbols)
            ):
                self.assertEqual(actual_plan(expected, "decoded trace"),
                                 {"source_binding_matches": matched})
        for symbols in ([pattern, pattern], [{"kind": "s"}], [None]):
            with self.subTest(symbols=symbols), patch(
                "ml_orca.collect.run_workload_comparison.trace_records", return_value=records(symbols)
            ):
                with self.assertRaises(ValueError):
                    actual_plan(expected, "ambiguous trace")
        with patch("ml_orca.collect.run_workload_comparison.trace_records",
                   return_value=[{"kind": "candidate_context", "field": "query_input_context",
                                  "value": {"input_context": {"plan_slice": {"status": "error"}}}}]):
            with self.assertRaises(ValueError):
                actual_plan(expected, "failed slice")

    def test_rule_bindings_require_one_occurrence_and_the_same_rule_identity(self) -> None:
        upper = {"symbol": "e0", "kind": "e", "bound": True}
        lower = {"symbol": "e1", "kind": "e", "bound": True}
        pattern = {"rule_hash": "fusion", "symbols": [upper, lower]}
        expected = {"rule_binding_matches": [pattern]}
        def event(symbols, rule_hash="fusion", complete=True):
            return {"kind": "rule_candidate", "rule_hash": rule_hash,
                    "binding_context": {"rule_hash": rule_hash, "source_bindings": {
                        "scope": "matched_source_symbols", "symbols": symbols, "complete": complete}}}
        for records, matches in (([event([upper, lower])], [pattern]),
                                 ([event([upper]), event([lower])], []),
                                 ([event([upper, lower], "another")], []),
                                 ([event([upper, lower], complete=False)], []),
                                 ([], [])):
            with self.subTest(records=records), patch(
                "ml_orca.collect.run_workload_comparison.trace_records", return_value=records
            ):
                self.assertEqual(actual_plan(expected, "decoded trace"), {"rule_binding_matches": matches})
        wrong = event([upper, lower])
        wrong["binding_context"]["rule_hash"] = "another"
        malformed = event([upper, lower])
        malformed["binding_context"]["source_bindings"] = None
        for records in ([wrong], [event([upper, upper])], [malformed]):
            with patch("ml_orca.collect.run_workload_comparison.trace_records", return_value=records):
                with self.assertRaises(ValueError):
                    actual_plan(expected, "invalid source binding")
        with patch("ml_orca.collect.run_workload_comparison.trace_records", return_value=[]):
            with self.assertRaises(ValueError):
                actual_plan({"rule_binding_matches": [{"rule_hash": "fusion", "symbols": [None]}]}, "")

    def test_root_metadata_keeps_absence_unknown_and_empty_distinct(self):
        from native_routes import root_column_changes
        def tree(facts):
            return {"nodes": [{"path": "r", "column_facts": facts}]}
        self.assertEqual(root_column_changes(tree({}), tree({"keys": None})),
                         [{"field": "keys", "target": None}])
        self.assertEqual(root_column_changes(tree({"keys": None}), tree({"keys": []})),
                         [{"field": "keys", "source": None, "target": []}])
        with self.assertRaisesRegex(ValueError, "one captured root"):
            root_column_changes(tree({}), {"nodes": []})

    def test_route_draft_requires_a_stable_source_on_both_runs(self):
        plans = [{"name": "replacement", "policy": "isolate.policy"}]
        observed = {"kind": "rule_route", "route_sequence": 2,
                    "route_input_context": {"template_fingerprint": "0123456789abcdef"}}
        pattern = {"route_sequence": 2, "source_fingerprint": "0123456789abcdef"}
        with patch("run_e2e_cases.run_plan") as run, \
             patch("run_e2e_cases.read_records", return_value=[observed]), \
             patch("run_e2e_cases.draft_routes", return_value=[pattern]):
            self.assertEqual(draft_replacement(None, "SELECT 1", plans, 2), {"rule_source_routes": [pattern]})
            probe, capture = run.call_args_list
            self.assertNotIn("template_bindings", probe.kwargs["config"])
            self.assertEqual(capture.kwargs["config"], capture_config([pattern]))
            self.assertEqual(capture.args[2], dict(plans[0], trace=True))
            with self.assertRaisesRegex(ValueError, "found 0"):
                draft_replacement(None, "SELECT 1", plans, 1)
            observed["route_input_context"]["template_fingerprint"] = "fedcba9876543210"
            with self.assertRaisesRegex(ValueError, "source changed"):
                draft_replacement(None, "SELECT 1", plans, 2)

    def test_grouped_receipt_requires_correlated_read_evidence(self):
        from native_checks import _require_receipt
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            for evidence in ({}, {"correlated_reads_checked": 1}, {"correlated_reads_checked": False}):
                (folder / "receipt.json").write_text(json.dumps({"kernel_checked": True, **evidence}))
                with self.assertRaisesRegex(ValueError, "correlated_reads_checked"):
                    _require_receipt(folder, {"correlated_reads_checked": True})

    def test_grouped_candidate_must_share_one_rule_application(self):
        from native_routes import match_routes
        pattern = {"rule_hash": "example", "operators": ["owner"], "candidate_sequence": 1}
        deferred = dict(pattern, experiment="run", route_sequence=9, source_fingerprint="source",
                        snapshot={}, bindings={"t": "r/0"}, target_operators=["owner", "deferred"])
        grouped = dict(deferred, candidate_sequence=2, target_snapshot={"complete": True},
                       target_operators=["owner", "CLogicalGbAgg", "CLogicalLeftOuterApply"])
        with patch("native_routes.source_route_occurrences", return_value=[deferred, grouped]):
            _, selected = match_routes([], [pattern], grouped_presence=True)
            self.assertEqual(selected[0]["grouped_candidate"]["candidate_sequence"], 2)
        for others in ([], [grouped, grouped], [dict(grouped, route_sequence=8)],
                       [dict(grouped, experiment="other")], [dict(grouped, bindings={})],
                       [dict(grouped, rule_hash="other")], [dict(grouped, snapshot={"different": True})]):
            with self.subTest(others=others), patch("native_routes.source_route_occurrences",
                    return_value=[deferred, *others]), self.assertRaisesRegex(ValueError, "same rule binding"):
                match_routes([], [pattern], grouped_presence=True)

    def test_source_routes_require_one_live_occurrence_not_query_input(self) -> None:
        import copy
        snapshot = {"schema": "pgorca.dsl.plan-template.v1", "complete": True,
                    "nodes": [{"path": "r", "orca_operator": "CLogicalProject"}]}
        route = {"kind": "rule_route", "route_sequence": 2, "group": 7,
                 "group_expression": 0, "memo_version": 9, "experiment": "capture",
                 "route_input_context": {"capture": "before_evaluation",
                     "scope": "source_before_match_view", "template_route": 2,
                     "template_fingerprint": "0123456789abcdef", "plan_template": snapshot}}
        candidate = {"kind": "rule_candidate", "sequence": 1, "group": 7,
                     "group_expression": 0, "memo_version": 9, "experiment": "capture",
                     "status": "ready_cbo", "evaluated": True, "rule_hash": "fusion",
                     "source_fingerprint": "0123456789abcdef",
                     "input_context": {"root": {"reference_key": "0123456789abcdef"}},
                     "binding_context": {"capture": "after_evaluation", "rule_hash": "fusion",
                         "source_bindings": {"scope": "matched_source_symbols",
                                             "complete": True, "symbols": []}}}
        pattern = {"rule_hash": "fusion", "route_sequence": 2, "operators": ["CLogicalProject"]}
        expected = {"rule_source_routes": [pattern]}
        captures = source_route_occurrences([route, candidate])
        self.assertEqual(len(captures), 1)
        self.assertIs(captures[0]["snapshot"], snapshot)
        self.assertIs(captures[0]["bindings"], candidate["binding_context"]["source_bindings"])
        with self.assertRaisesRegex(ValueError, "constructed target"):
            draft_routes([route, candidate])
        with patch("ml_orca.collect.run_workload_comparison.trace_records", return_value=[route, candidate]):
            self.assertEqual(actual_plan(expected, "decoded trace"), expected)
        closed = {"kind": "rule_route_outcome", "route_sequence": 2}
        query = {"kind": "candidate_context", "field": "query_input_context",
                 "value": {"input_context": {"plan_template": snapshot}}}
        for records in ([candidate], [query, candidate], [candidate, route],
                        [route, closed, candidate], [route, {"kind": "experiment_outcome"}, candidate]):
            self.assertEqual(source_route_occurrences(records), [])
        changes = [
            lambda r, c: c.update(group=8),
            lambda r, c: c.update(group_expression=1),
            lambda r, c: c.update(memo_version=10),
            lambda r, c: c.update(memo_version=9.0),
            lambda r, c: c.update(experiment="another"),
            lambda r, c: c.update(evaluated=False),
            lambda r, c: c.update(source_fingerprint="fedcba9876543210"),
            lambda r, c: c.update(context_resolution_errors=["input_context"]),
            lambda r, c: c["input_context"]["root"].update(reference_key="fedcba9876543210"),
            lambda r, c: c["binding_context"].update(rule_hash="another"),
            lambda r, c: c["binding_context"].update(capture="before_evaluation"),
            lambda r, c: c["binding_context"]["source_bindings"].update(complete=False),
            lambda r, c: r["route_input_context"].update(template_route=3),
            lambda r, c: r["route_input_context"].update(template_route=2.0),
            lambda r, c: r["route_input_context"].update(scope="query_input"),
            lambda r, c: r["route_input_context"]["plan_template"].update(complete=False),
        ]
        for change in changes:
            r, c = copy.deepcopy(route), copy.deepcopy(candidate)
            change(r, c)
            with self.subTest(change=change), self.assertRaises(ValueError):
                source_route_occurrences([r, c])
        # A newer route replaces the prior route even if its group is the same.
        wrong = copy.deepcopy(route)
        wrong["route_input_context"]["template_fingerprint"] = "fedcba9876543210"
        with self.assertRaises(ValueError):
            source_route_occurrences([route, wrong, candidate])

        # Optional targets are the same evaluated candidate, not another route,
        # a debug plan or a claim that the source and target are equivalent.
        candidate["target_fingerprint"] = "fedcba9876543210"
        construction = {"definitions": [], "bindings": {
            "scope": "materialized_constructor_symbols", "symbols": [], "complete": True}}
        candidate["binding_context"]["target_context"] = {
            "capture": "after_instantiation", "scope": "constructed_rule_target",
            "fingerprint": "fedcba9876543210", "plan_template": snapshot, "construction": construction}
        captured = source_route_occurrences([route, candidate])[0]
        self.assertIs(captured["target_snapshot"], snapshot)
        self.assertIs(captured["construction"], construction)
        self.assertEqual(captured["target_operators"], ["CLogicalProject"])
        draft = draft_routes([route, candidate, dict(candidate, sequence=2)])
        self.assertEqual(draft, [dict(pattern, source_fingerprint="0123456789abcdef",
                                      target_fingerprint="fedcba9876543210",
                                      target_operators=["CLogicalProject"])])
        with tempfile.TemporaryDirectory() as directory:
            args = SimpleNamespace(artifact_dir=Path(directory), policy_dir=Path(directory))
            setting = experiment_setting(args, {"rule_source_routes": draft})
            fixture, = Path(directory).glob("*.yaml")
            self.assertIn(str(fixture.resolve()), setting)
            self.assertIn("template_route: 2\ntemplate_fingerprint: 0123456789abcdef\n", fixture.read_text())
            self.assertIn("trace_rule_edges: false\n", fixture.read_text())
            self.assertEqual(experiment_setting(args, dict(expected, stats_experiment=fixture.name)), setting)
            experiment_setting(args, {"rule_source_routes": draft, "rule_edges": []})
            self.assertTrue(any("trace_rule_edges: true\n" in p.read_text() for p in Path(directory).glob("*.yaml")))
        by_source = dict(draft[0])
        del by_source["route_sequence"]
        self.assertNotIn("template_route:", capture_config([by_source]))
        self.assertIn("template_fingerprint: 0123456789abcdef\n", capture_config([by_source]))
        for bad in ([], [pattern], [dict(draft[0], route_sequence=True)],
                    [dict(draft[0], route_sequence=None)], draft + [by_source],
                    [by_source, dict(by_source, source_fingerprint="fedcba9876543210")],
                    [dict(draft[0], source_fingerprint="0123456789abcdef\n")],
                    draft + [dict(draft[0], route_sequence=3)]):
            with self.assertRaises(ValueError):
                capture_config(bad)
        for change in (
            lambda c: c.pop("target_fingerprint"),
            lambda c: c.update(target_fingerprint="0123456789abcdef"),
            lambda c: c["binding_context"].update(target_context=None),
            lambda c: c["binding_context"]["target_context"].update(capture="before_evaluation"),
            lambda c: c["binding_context"]["target_context"].update(scope="source_before_match_view"),
            lambda c: c["binding_context"]["target_context"].update(fingerprint="invalid"),
            lambda c: c["binding_context"]["target_context"].update(plan_template=None),
            lambda c: c["binding_context"]["target_context"]["plan_template"].update(complete=False),
            lambda c: c["binding_context"]["target_context"]["plan_template"].update(nodes=[]),
        ):
            wrong = copy.deepcopy(candidate)
            change(wrong)
            with self.subTest(change=change), self.assertRaises(ValueError):
                source_route_occurrences([route, wrong])

        tree = "CLogicalProject/0"
        route["route_input_context"]["source_tree"] = {
            "encoding": "preorder_operator_arity", "complete": True, "nodes": tree}
        selected = dict(rule_hash="fusion", source_tree=tree, memo_output_columns=[],
                        target_operators=captured["target_operators"])
        outcome = {"kind": "rule_candidate_outcome", "rule_hash": "fusion", "experiment": "capture",
                   "candidate_sequence": 1, "status": "memo_inserted"}
        other = dict(candidate, sequence=2)
        other_outcome = dict(outcome, candidate_sequence=2, status="memo_duplicate")
        records = [route, candidate, other, outcome]
        with patch("memo_scope.memo_output_columns", return_value=[]):
            found = source_route_occurrences([*records, other_outcome], [selected])
            self.assertEqual([o["candidate_sequence"] for o in found if "memo_output_columns" in o], [1])
            with self.assertRaisesRegex(ValueError, "multiple Memo candidates"):
                source_route_occurrences([*records, dict(other_outcome, status="memo_inserted")], [selected])
            with self.assertRaisesRegex(ValueError, "no unique Memo insertion outcome"):
                source_route_occurrences(records, [selected])

    def test_native_instance_gate_uses_canonical_identity_and_requires_targets(self) -> None:
        rule = (SCRIPT_DIR / "e2e/suites/compute_concat_items/rules").read_text().splitlines()[-1]
        # Captured from ORCA's printer: inline operands get generated aliases.
        # Do not reimplement that normalization in the test runner.
        canonical_rule = ("Compute<e0 a0 s0>(Compute<p0 a1 s1>(Input<t0>))|Compute<p1 a2 s2>(Input<t1>)|"
            "DepsDisjoint(e0,s1);AttrsUnion(a2,a0,a1);SchemaUnion(s2,s1,s0);ErrorFree(e0);Deterministic(e0);"
            "ErrorFree(n0);Deterministic(n0);ErrorFree(e1);Deterministic(e1);Item(n0,a6,e1) := p0;"
            "t1 := t0;p2 := Item(n0,a6,e1);p1 := ExprConcat(p2,e0)")
        output = "Rule: " + canonical_rule + "\n"
        self.assertEqual(native_rule_texts(output), {"139055af52f86b98": canonical_rule})
        self.assertNotIn("139055af52f86b98", native_rule_texts("Rule: " + rule + "\n"))
        pattern = {"rule_hash": "139055af52f86b98", "operators": ["CLogicalProject"]}
        occurrence = {**pattern, "route_sequence": 2, "candidate_sequence": 1,
                      "snapshot": {"source": True}, "bindings": {"binding": True}}
        checker = MagicMock(return_value={"status": "CONDITIONAL_NATIVE_INSTANCE"})
        # The regular capture provenance checks are tested above; this test
        # isolates the new gate without requiring Java/Rocq in default CI.
        with tempfile.TemporaryDirectory() as directory, \
             patch.dict("os.environ", {"WETUNE_HOME": directory}), \
             patch.dict(sys.modules, {"native_instance": SimpleNamespace(check_native_instance=checker)}), \
             patch.object(sys, "path", list(sys.path)), \
             patch("native_routes.source_route_occurrences", return_value=[occurrence]), \
             patch("ml_orca.collect.run_workload_comparison.trace_records", return_value=[]):
            expected = {"rule_source_routes": [pattern]}
            with self.assertRaisesRegex(ValueError, "constructed target"):
                check_native_routes(expected, output, Path(directory))
            checker.assert_not_called()
            occurrence["target_snapshot"] = {"target": True}
            with self.assertRaisesRegex(ValueError, "canonical rule text"):
                check_native_routes(expected, "", Path(directory))
            self.assertEqual(check_native_routes(expected, output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs, {"observe_compute": False, "equivalence_mode": "OUTCOME_EQ"})
            args = checker.call_args.args
            self.assertEqual(args[:3], (canonical_rule, occurrence["snapshot"], occurrence["target_snapshot"]))
            with patch("native_checks.bind_source_captures", return_value={"checked_binding": True}) as binder:
                self.assertEqual(args[3]({"manifest": True}), {"checked_binding": True})
                binder.assert_called_once_with(occurrence["bindings"], {"manifest": True})
            self.assertEqual(check_native_routes(
                {**expected, "native_observation": "all_source_outputs"}, output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs, {"observe_compute": True, "equivalence_mode": "OUTCOME_EQ"})
            self.assertEqual(check_native_routes(
                {**expected, "native_equivalence_mode": "BAG_EQ"}, output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs, {"observe_compute": False, "equivalence_mode": "BAG_EQ"})
            self.assertEqual(check_native_routes(
                {**expected, "native_equivalence_mode": "BAG_OUTCOME_EQ"}, output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs,
                             {"observe_compute": False, "equivalence_mode": "BAG_OUTCOME_EQ"})
            self.assertEqual(check_native_routes(
                {**expected, "native_equivalence_mode": "BAG_OUTCOME_EQ", "native_observation": "source_outputs"},
                output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs,
                             {"observe_compute": False, "observe_outputs": True, "equivalence_mode": "BAG_OUTCOME_EQ"})
            self.assertEqual(check_native_routes(
                {**expected, "native_equivalence_mode": "BAG_OUTCOME_EQ", "native_observation": "dsl_source_outputs"},
                output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs, {"observe_compute": False, "observe_outputs": True,
                "equivalence_mode": "BAG_OUTCOME_EQ", "row_interface": "dsl_outputs"})
            self.assertEqual(check_native_routes(
                {**expected, "native_observation": "source_row_stream"}, output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs, {"observe_compute": False,
                "equivalence_mode": "OUTCOME_EQ", "execution_model": "ROW_STREAM"})
            self.assertEqual(check_native_routes(
                {**expected, "native_observation": "deferred_rule"}, output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs, {"observe_compute": False,
                "observe_deferred": True, "equivalence_mode": "OUTCOME_EQ"})
            self.assertEqual(check_native_routes(
                {**expected, "native_template_proof_route": "manual"}, output, Path(directory)), 1)
            self.assertEqual(checker.call_args.kwargs["template_proof_route"], "manual")
            with self.assertRaisesRegex(ValueError, "unsupported template proof route"):
                check_native_routes({**expected, "native_observation": "memo_outputs",
                                     "native_template_proof_route": "automatic"}, output, Path(directory))
            deferred = MagicMock()
            calls = checker.call_count
            with patch.dict(sys.modules, {"native_subplan_consumer": SimpleNamespace(
                    check_subplan_query_observation=deferred)}):
                self.assertEqual(check_native_routes(
                    {**expected, "native_observation": "deferred_query"}, output, Path(directory)), 1)
                self.assertEqual(deferred.call_args.args[:2],
                                 (occurrence["snapshot"], occurrence["target_snapshot"]))
                self.assertEqual(checker.call_count, calls)
            group = MagicMock()
            with patch.dict(sys.modules, {
                    "native_group_observation": SimpleNamespace(check_group_observation=group),
                    "native_values": SimpleNamespace(snapshot_node=lambda _: {"column_facts": {"outer": [1]}})}):
                grouped = {**expected, "native_equivalence_mode": "BAG_OUTCOME_EQ"}
                with self.assertRaisesRegex(ValueError, "outer frame"):
                    check_native_routes({**grouped, "native_observation": "closed_group_bag_outcomes"},
                                        output, Path(directory))
                group.assert_not_called()
                self.assertEqual(check_native_routes(
                    {**grouped, "native_observation": "correlated_group_bag_outcomes"}, output, Path(directory)), 1)
                self.assertEqual(group.call_args.args[:2], (occurrence["snapshot"], occurrence["target_snapshot"]))
            owned = MagicMock()
            with patch.dict(sys.modules, {"native_function_instance": SimpleNamespace(
                    check_function_instance=owned)}):
                self.assertEqual(check_native_routes(
                    {**expected, "native_observation": "restored_function_program"}, output, Path(directory)), 1)
                self.assertEqual(owned.call_args.args[:3],
                                 (canonical_rule, occurrence["snapshot"], occurrence["target_snapshot"]))
                with patch("native_checks.bind_source_captures", return_value={"checked": True}) as binder:
                    self.assertEqual(owned.call_args.args[3]({"captures": []}), {"checked": True})
                    binder.assert_called_once_with(occurrence["bindings"], {"captures": []})
                owned.side_effect = ValueError("unclosed function phase")
                with self.assertRaisesRegex(ValueError, "unclosed function phase"):
                    check_native_routes({**expected, "native_observation": "restored_function_program"}, output, Path(directory))
                self.assertEqual(checker.call_count, calls)
            for options in ({"native_equivalence_mode": "UNKNOWN"},
                            {"native_equivalence_mode": "BAG_EQ", "native_observation": "restored_function_program"},
                            {"native_equivalence_mode": "BAG_EQ", "native_observation": "deferred_rule"},
                            {"native_equivalence_mode": "BAG_EQ", "native_observation": "deferred_query"},
                            {"native_equivalence_mode": "BAG_EQ", "native_observation": "all_source_outputs"},
                            {"native_equivalence_mode": "BAG_EQ", "native_observation": "source_row_stream"},
                            {"native_equivalence_mode": "BAG_OUTCOME_EQ", "native_observation": "all_source_outputs"},
                            {"native_equivalence_mode": "BAG_OUTCOME_EQ", "native_observation": "source_row_stream"},
                            {"native_equivalence_mode": "OUTCOME_EQ", "native_observation": "source_outputs"},
                            {"native_equivalence_mode": "BAG_EQ", "native_observation": "source_outputs"},
                            {"native_equivalence_mode": "OUTCOME_EQ", "native_observation": "dsl_source_outputs"}):
                with self.assertRaisesRegex(ValueError, "unsupported native instance equivalence mode"):
                    check_native_routes({**expected, **options}, output, Path(directory))
            with self.assertRaisesRegex(ValueError, "unknown native instance observation"):
                check_native_routes({**expected, "native_observation": "computed_items_only"},
                                    output, Path(directory))
            checker.side_effect = ValueError("unclosed kernel obligation")
            with self.assertRaisesRegex(ValueError, "kernel obligation"):
                check_native_routes(expected, output, Path(directory))
            self.assertEqual(check_native_routes({}, "", Path(directory)), 0)

    def test_native_execution_gate_is_separate_from_rule_artifact(self) -> None:
        rule = "Input<t0>|Input<t1>|t1 := t0"
        output = "Rule: " + rule + "\n"
        rule_hash = next(iter(native_rule_texts(output)))
        occurrence = {"rule_hash": rule_hash, "operators": ["CLogicalGet"], "route_sequence": 1, "candidate_sequence": 2,
                      "snapshot": {"source": True}, "target_snapshot": {"target": True}}
        paths = {"source_scalar_path": [1, 0], "scalar_path": [1, 0], "lookup_path": [0]}
        expected = {"native_observation": "selected_scalar_consumer", "execution_observation": paths,
                    "rule_source_routes": [{"rule_hash": rule_hash, "operators": ["CLogicalGet"]}]}
        checker = MagicMock()
        artifact = MagicMock()
        with tempfile.TemporaryDirectory() as directory, \
             patch.dict("os.environ", {"WETUNE_HOME": directory}), \
             patch.dict(sys.modules, {"native_instance": SimpleNamespace(check_native_instance=artifact),
                 "native_execution_observation": SimpleNamespace(check_execution_observation=checker)}), \
             patch.object(sys, "path", list(sys.path)), \
             patch("native_routes.source_route_occurrences", return_value=[occurrence]), \
             patch("native_checks.native_server_abi", return_value={"byteorder": "big"}), \
             patch("ml_orca.collect.run_workload_comparison.trace_records", return_value=[]) as reader:
            self.assertEqual(check_native_routes(expected, output, Path(directory)), 1)
            reader.assert_called_once_with(output)
            artifact.assert_not_called()
            self.assertEqual(checker.call_args.args[:4], (occurrence["snapshot"],
                occurrence["target_snapshot"], output, {**paths, "byteorder": "big"}))
            self.assertEqual((Path(directory) / "route-1-candidate-2/rule.txt").read_text(), rule + "\n")
            caller = {"nodes": [{"path": "r/0"}]}
            record = {"kind": "candidate_context", "field": "query_input_context",
                      "value": {"input_context": {"plan_template": caller}}}
            indirect = {**paths, "parameter_input_path": "r/0"}
            reader.return_value = [record]
            self.assertEqual(check_native_routes({**expected, "execution_observation": indirect},
                                                output, Path(directory)), 1)
            self.assertEqual(checker.call_args.args[3], {**paths, "byteorder": "big",
                "parameter_context": {"snapshot": caller, "input_path": "r/0"}})
            self.assertEqual(indirect, {**paths, "parameter_input_path": "r/0"})
            for records in ([], [record, record], [{**record, "value": {}}]):
                reader.return_value = records
                with self.assertRaisesRegex(ValueError, "actual query-input capture"):
                    check_native_routes({**expected, "execution_observation": indirect}, output, Path(directory))
            reader.return_value = [record]
            for evidence in (paths, indirect):
                with self.assertRaisesRegex(ValueError, "actual query-input capture"):
                    check_native_routes({**expected, "execution_observation": {
                        **evidence, "parameter_context": {"snapshot": caller, "input_path": "r/0"}}},
                        output, Path(directory))
            reader.return_value = []
            for bad in (None, {**paths, "byteorder": "little"}):
                old_receipt = Path(directory) / "route-1-candidate-2/receipt.json"
                old_receipt.write_text('{"kernel_checked": true}')
                with self.assertRaisesRegex(ValueError, "actual server ABI"):
                    check_native_routes({**expected, "execution_observation": bad}, output, Path(directory))
                self.assertFalse(old_receipt.exists())
            with self.assertRaisesRegex(ValueError, "equivalence mode"):
                check_native_routes({**expected, "native_equivalence_mode": "BAG_EQ"}, output, Path(directory))
            checker.side_effect = ValueError("unclosed execution obligation")
            with self.assertRaisesRegex(ValueError, "unclosed execution obligation"):
                check_native_routes(expected, output, Path(directory))

    def test_native_execution_abi_comes_from_local_server_configuration(self) -> None:
        with tempfile.TemporaryDirectory() as directory, patch.dict("os.environ", {"PG_CONFIG": directory + "/pg_config"}):
            (Path(directory) / "pg_config.h").write_text("/* capture header */")
            for macros, order in (("#define SIZEOF_VOID_P 8\n", "little"),
                                  ("#define SIZEOF_VOID_P 8\n#define WORDS_BIGENDIAN 1\n", "big")):
                with patch("run_e2e_cases.subprocess.check_output", side_effect=[directory, macros]):
                    self.assertEqual(native_server_abi()["byteorder"], order)
            with patch("run_e2e_cases.subprocess.check_output", side_effect=[directory, ""]), \
                 self.assertRaisesRegex(ValueError, "unknown local PostgreSQL server ABI"):
                native_server_abi()

    def test_kernel_capture_binding_uses_typed_paths_not_hidden_names(self) -> None:
        import copy
        upper = {"symbol": "e0", "kind": "e", "bound": True,
                 "source_paths": ["r/e:0"], "expression": {"nodes": []}}
        lower = {"symbol": "p0", "kind": "e", "bound": True,
                 "source_paths": ["r/0/e:0"], "expression": {"nodes": []}}
        value = {"symbol": "n0", "kind": "n", "bound": True,
                 "source_paths": ["r/0/e:0/Item:0"], "expression": {"nodes": []}}
        snapshot = {"scope": "matched_source_symbols", "complete": True, "symbols": [upper, lower, value]}
        manifest = {"scope": "rule_source_captures", "captures": [
            {"symbol": "e99", "kind": "e", "term": "capture_expr_list_7", "source_paths": lower["source_paths"]},
            {"symbol": "p77", "kind": "n", "term": "capture_scalar_3", "source_paths": value["source_paths"]}]}
        bound = bind_source_captures(snapshot, manifest)
        self.assertIs(bound["capture_expr_list_7"], lower)
        self.assertIs(bound["capture_scalar_3"], value)
        self.assertEqual(len(bound), 2)
        variants = []
        for field, replacement in (("source_paths", ["r/1/e:0"]), ("kind", "p"),
                                   ("source_paths", []), ("source_paths", ["r/0/e:0", "r/0/e:0"]),
                                   ("source_paths", ["r/0/e:0", "r/e:0"]),
                                   ("source_paths", ["r/0/e:0/Unknown:0"])):
            changed = copy.deepcopy(manifest)
            changed["captures"][0][field] = replacement
            variants.append((snapshot, changed))
        shared = copy.deepcopy(snapshot)
        shared["symbols"][1]["source_paths"].append("r/1/e:0")
        variants.append((shared, manifest)) # Cannot ignore another required source occurrence.
        duplicate = copy.deepcopy(manifest)
        duplicate["captures"].append(duplicate["captures"][0])
        variants.append((snapshot, duplicate))
        alias = copy.deepcopy(manifest)
        alias["captures"].append({**alias["captures"][0], "term": "capture_expr_list_8"})
        variants.append((snapshot, alias))
        for field, replacement in (("complete", False), ("symbols", [upper]),
                                   ("symbols", [upper, lower, lower])):
            changed = copy.deepcopy(snapshot)
            changed[field] = replacement
            variants.append((changed, manifest))
        for field, replacement in (("bound", False), ("expression", None), ("expression", []),
                                   ("expressions", None), ("columns", None),
                                   ("unsupported_payload", True)):
            changed = copy.deepcopy(snapshot)
            changed["symbols"][1][field] = replacement
            variants.append((changed, manifest))
        for native, captures in variants:
            with self.subTest(native=native, captures=captures):
                with self.assertRaises(ValueError):
                    bind_source_captures(native, captures)

    def test_kernel_capture_binding_keeps_typed_window_metadata(self) -> None:
        for kind, field, payload in (("o", "orders", [[{"null_treatment": 1}]]),
                                     ("m", "frames", [{"empty": True}])):
            binding = {"symbol": kind + "0", "kind": kind, "bound": True,
                       "source_paths": [f"r/{kind}:0"], field: payload}
            snapshot = {"scope": "matched_source_symbols", "complete": True, "symbols": [binding]}
            manifest = {"scope": "rule_source_captures", "captures": [
                {"kind": kind, "term": "metadata", "source_paths": binding["source_paths"]}]}
            self.assertIs(bind_source_captures(snapshot, manifest)["metadata"], binding)
            for malformed in (None, {}, [None], [0]):
                with self.subTest(kind=kind, malformed=malformed), self.assertRaises(ValueError):
                    bind_source_captures({**snapshot, "symbols": [{**binding, field: malformed}]}, manifest)
            with self.assertRaises(ValueError):
                bind_source_captures({**snapshot, "symbols": [{**binding, "kind": "e"}]}, manifest)

    def test_transfer_models_are_frozen_before_target_observations(self) -> None:
        result = transport_check([1, 2, 4], [3, 5, 9], [1, 3, 8], [3, 7, 17])
        self.assertEqual(result['mae']['affine_rows'], 0)
        self.assertEqual(result['extrapolated'], [False, False, True])
        changed = transport_check([1, 2, 4], [3, 5, 9], [1, 3, 8], [30, 70, 170])
        self.assertEqual(changed['predictions'], result['predictions'])
        self.assertEqual(changed['source_fit'], result['source_fit'])
        self.assertGreater(changed['mae']['affine_rows'], 0)
        with self.assertRaises(ValueError):
            transport_check([1, 2, 4], [3, 5, 9], [1], [])

    def test_result_comparison_uses_bags_only_for_unordered_queries(self) -> None:
        self.assertEqual(result_semantics('SELECT a FROM t'), 'bag')
        self.assertEqual(result_semantics('SELECT a FROM t ORDER BY a'), 'ordered')
        self.assertEqual(result_semantics('SELECT a FROM t UNION SELECT a FROM u ORDER BY 1'), 'ordered')
        self.assertEqual(result_semantics('SELECT a FROM (SELECT a FROM t ORDER BY a) s'), 'bag')
        self.assertEqual(result_semantics('SELECT 1; SELECT 2'), 'ordered')
        self.assertEqual(result_semantics("SELECT 'unterminated"), 'ordered')
        self.assertEqual(result_semantics('SELECT 1 /*'), 'ordered')
        a = {'rows_rc': 0, 'rows_hash': 'first', 'rows_bag_hash': 'same', 'result_semantics': 'bag'}
        b = {**a, 'rows_hash': 'second'}
        self.assertTrue(results_equal(a, b))
        self.assertFalse(results_equal(a, {**b, 'rows_bag_hash': 'different'}))
        self.assertFalse(results_equal(a, {**b, 'rows_rc': 1}))
        self.assertFalse(results_equal({**a, 'result_semantics': 'ordered'}, {**b, 'result_semantics': 'ordered'}))
        self.assertFalse(results_equal(a, {**b, 'result_semantics': 'ordered'}))
        self.assertFalse(results_equal(a, {**b, 'rows_bag_hash': None}))

    def test_template_dimensions_share_features_across_rule_identities(self) -> None:
        features = {'source_nodes': 3, 'constraint_count': 5}
        graph = {'nodes': [{'rule_hash': h, 'template_features': features} for h in ('r', 's')]}
        cells = [{'axis': axis, 'band': 8, 'rule_hash': h, 'complete': True, 'evaluated': 1,
                  'case_id': 'a:1', 'dataset': 'a'} for h in ('r', 's') for axis in ('nodes', 'scalar_nodes')]
        result = pooled_cells(template_cells(cells, graph))
        self.assertEqual(len(result), 3)
        self.assertTrue(all(c['evaluated'] == 2 for c in result))
        self.assertEqual(next(c['band'] for c in result if c['axis'] == 'template_joint'), (2, 4, 8))
        two_apps = result + [{**c, 'case_id': 'b:1', 'dataset': 'b'} for c in result]
        self.assertEqual(validate_dimensions(two_apps), validate_dimensions(json.loads(json.dumps(two_apps))))
        with self.assertRaises(ValueError):
            template_cells(cells, {'nodes': graph['nodes'][:1]})
        with self.assertRaises(ValueError):
            template_cells(cells, {'nodes': [{'rule_hash': 'r'}]})

    def test_generic_dimensions_are_pre_evaluation_and_keep_zero_distinct(self) -> None:
        row = {'evaluated': True, 'input_context': {'capture': 'before_evaluation',
               'scope': 'source_before_match_view', 'source_shape': {'complete': True,
               'pattern_nodes': 0, 'nodes': 6, 'scalar_nodes': 4, 'depth': 3},
               'root': {'stats_source': 'memo_group', 'rows': 0}}}
        bins, _ = condition_bins(row)
        self.assertEqual(bins['relational_nodes'], 2)
        self.assertEqual(bins['scalar_nodes'], 4)
        self.assertEqual(bins['root_rows'], 0)
        row['input_context']['root']['stats_source'] = 'missing'
        self.assertIsNone(condition_bins(row)[0]['root_rows'])
        row['input_context']['capture'] = 'after_evaluation'
        self.assertTrue(all(v is None for v in condition_bins(row)[0].values()))

    def test_dimension_validation_excludes_application_and_rule_identity(self) -> None:
        def cell(app, query, band, count, positives):
            return {'case_id': query, 'dataset': app, 'axis': 'nodes', 'band': band,
                    'complete': True, 'rule_hash': 'ignored', 'evaluated': count,
                    'ready_cbo': positives, 'match_log_sum': positives,
                    'match_log_square_sum': positives}
        data = [cell(app, app+':1', band, 1, band-1) for app in ('a', 'b') for band in (1, 2)]
        pooled = pooled_cells(data)
        for c in data:
            c['rule_hash'] = 'a-different-rule'
        self.assertEqual(pooled_cells(data), pooled)
        for result in validate_dimensions(pooled):
            self.assertEqual(result['baseline_mse'], .25)
            self.assertEqual(result['dimension_mse'], 0)
            self.assertEqual(result['known_fraction'], 1)
        mixed = [cell(app, app+':1', 1, 2, 1) for app in ('a', 'b')]
        for result in validate_dimensions(pooled_cells(mixed)):
            self.assertEqual(result['dimension_mse'], .25)  # Not zero error on cell means.
        unequal = [cell('a', 'a:1', 1, 99, 0), cell('a', 'a:2', 2, 1, 1), cell('b', 'b:1', 3, 1, 0)]
        for result in validate_dimensions(pooled_cells(unequal)):
            heldout = next(f for f in result['folds'] if f['heldout_application'] == 'b')['queries'][0]
            self.assertEqual(heldout['baseline_mse'], .25)  # Query equal, not 1/100 positive.
            self.assertEqual(heldout['dimension_mse'], .25)  # Unseen band falls back to training only.
            self.assertEqual(heldout['known_fraction'], 0)

    def test_frozen_dimensions_do_not_refit_or_hide_rare_positives(self) -> None:
        def cell(query, band, n, positives):
            return {'case_id': query, 'dataset': query.split(':')[0], 'axis': 'nodes',
                    'band': band, 'evaluated': n, 'ready_cbo': positives,
                    'match_log_sum': positives, 'match_log_square_sum': positives}
        frozen = json.loads(json.dumps(fit_dimensions([
            cell('train:1', 1, 99, 0), cell('train:2', 2, 1, 1)])))
        snapshot = json.dumps(frozen, sort_keys=True)
        # Unknown and missing bins fall back to the query-equal training mean (1/2).
        test = [cell('test:1', 4, 99, 0), cell('test:1', None, 1, 1)]
        scored = next(r for r in score_dimensions(frozen, test) if r['target'] == 'ready')
        self.assertEqual(scored['dimension_mse'], .25)
        self.assertEqual(scored['known_fraction'], 0)
        self.assertEqual(scored['positive_rate'], .01)
        self.assertEqual(scored['dimension_positive_brier'], .25)
        self.assertEqual(scored['dimension_negative_brier'], .25)
        score_dimensions(frozen, [cell('test:1', 1, 100, 100)])
        self.assertEqual(json.dumps(frozen, sort_keys=True), snapshot)
        with self.assertRaises(ValueError):
            score_dimensions(frozen, [cell('train:1', 1, 1, 0)])
        negative = next(r for r in score_dimensions(frozen, [cell('test:1', 1, 100, 0)])
                        if r['target'] == 'ready')
        self.assertIsNone(negative['dimension_positive_brier'])

    def test_curve_models_and_failed_designs(self) -> None:
        xs = [1, 2, 4, 8]
        self.assertEqual(model_check(xs, [3]*4)['leave_one_scale_out_mae']['constant'], 0)
        self.assertAlmostEqual(model_check(xs, [2*x+3 for x in xs])['leave_one_scale_out_mae']['affine_rows'], 0)
        with self.assertRaises(ValueError):
            model_check([1, 1, 2], [1, 2, 3])
        with self.assertRaises(ValueError):
            model_check([1, 2, 3], [1, float('nan'), 3])
        report = {'manifest': {'scales': xs, 'rule_hash': 'r', 'timing_repeats': 7},
                  'points': [{'rows': x, 'runner_returncode': 1} for x in xs]}
        result = summarize_curve(report)
        self.assertFalse(result['complete_design'])
        self.assertIsNone(result['execution_model'])
        self.assertIsNone(result['search_constant'])
        self.assertEqual(len(result['points']), 4)
        # Plotting remains optional for framework CI; verify the failed-data domain directly.
        from ml_orca.experiments.profile_data_scale import render
        axes = MagicMock()
        axes.flat = [MagicMock() for _ in range(4)]
        plotting = MagicMock()
        plotting.subplots.return_value = (MagicMock(), axes)
        with tempfile.TemporaryDirectory() as directory, patch('ml_orca.experiments.profile_data_scale.chinese_plotting', return_value=plotting):
            render(report, Path(directory), None)
        for ax in axes.flat:
            ax.set_xlim.assert_called_once_with(min(xs)/1.2, max(xs)*1.2)

    def test_curve_search_stages_preserve_ready_without_new_root(self) -> None:
        row = {'delta': {'attempts': 9, 'memo_expressions': 0}, 'search': {'complete': True,
               'delta': {'cost:costed': -2}}, 'pairs': [], 'target_attempts': 4,
               'target_ready': 1, 'target_root_inserted': 0, 'rule_deltas': {
                   'r': {'attempts': 4, 'ready_cbo': 1, 'memo_duplicate': 1}}}
        report = {'manifest': {'scales': [10], 'rule_hash': 'r', 'timing_repeats': 7},
                  'points': [{'rows': 10, 'runner_returncode': 0, 'evidence': {'runs': [row]}}]}
        point = summarize_curve(report)['points'][0]
        self.assertEqual(point['target_attempts'], 4)
        self.assertEqual(point['target_ready'], 1)
        self.assertEqual(point['target_root_inserted'], 0)
        self.assertEqual(point['target_stages']['memo_duplicate'], 1)
        self.assertEqual(point['physical_search_delta']['cost:costed'], -2)
        row['pairs'] = [{'delta_planning_ms': 1, 'delta_execution_ms': 0,
                         'delta_plan_plus_execution_ms': 1} for _ in range(7)]
        self.assertIsNone(summarize_curve(report)['execution_model'])
        row['search']['complete'] = False
        invalid = summarize_curve(report)['points'][0]
        self.assertFalse(invalid['audited'])
        self.assertIsNone(invalid['target_stages'])
        self.assertIsNone(invalid['physical_search_delta'])

    def test_data_scale_template_is_explicit_and_preserves_sql(self) -> None:
        template = 'INSERT INTO t SELECT i FROM generate_series(1, ${rows}) g(i);\nANALYZE;'
        setups = scale_setups(template, [1250, 2500])
        self.assertEqual(setups[1250], template.replace('${rows}', '1250'))
        self.assertEqual(setups[2500], template.replace('${rows}', '2500'))
        for invalid in ([], [0], [-1], [True], [1, 1]):
            with self.assertRaises(ValueError):
                scale_setups(template, invalid)
        with self.assertRaises(ValueError):
            scale_setups('SELECT 1', [10])
        with self.assertRaises(KeyError):
            scale_setups(template + ' SELECT ${unknown}', [10])

    def test_pair_report_reuses_audit_and_does_not_fabricate_cardinality(self) -> None:
        scenario = {'stats_experiment': '/tmp/observation.yaml', 'arms': {
            'off': {'experiment_outcomes': [{'stats_targets': []}]},
            'cbo': {'experiment_outcomes': [{'stats_targets': []}]}}}
        comparison = {'rule_profile': {'rule_hash': 'r', 'scenarios': [scenario]}}
        rows = [{'pairs': [{'delta_planning_ms': 2, 'delta_execution_ms': -3},
                           {'delta_planning_ms': None, 'delta_execution_ms': None}]}]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'comparison.json'
            path.write_text(json.dumps(comparison))
            with patch('ml_orca.experiments.profile_rule_pair.cbo_contribution', return_value=rows) as audit:
                result = paired_evidence(path)
                manifest = audit.call_args.args[0]
                self.assertEqual(manifest['targets'], [])
                self.assertEqual(manifest['points'][0]['factors'], [])
                self.assertEqual(result['runs'][0]['pairs'][0]['delta_plan_plus_execution_ms'], -1)
                self.assertIsNone(result['runs'][0]['pairs'][1]['delta_plan_plus_execution_ms'])
            scenario['arms']['cbo']['experiment_outcomes'][0]['stats_targets'] = [{'requested_rows': 100}]
            path.write_text(json.dumps(comparison))
            with self.assertRaisesRegex(ValueError, 'sweep reporter'):
                paired_evidence(path)

    def test_exported_corpus_uses_normal_workload_comparator(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'corpus/app').mkdir(parents=True)
            schema = b'CREATE TABLE t (k int);\n'
            (root / 'corpus/app/schema.sql').write_bytes(schema)
            cases = [{'dataset': 'app', 'cases': [{'case_id': 'app:7', 'query': 'SELECT count(*) FROM t;'}]}]
            export_workload(cases, root / 'corpus', root / 'export')
            self.assertEqual((root / 'export/app/schema.sql').read_bytes(), schema)
            self.assertEqual((root / 'export/app/sql/7.sql').read_text(), cases[0]['cases'][0]['query'])
            with self.assertRaises(FileExistsError):
                export_workload(cases, root / 'corpus', root / 'export')
            base = b'CREATE TABLE t (k int PRIMARY KEY, v int);\n'
            patched = base + b'\n-- WeTune schema patches\nALTER TABLE t ALTER COLUMN v SET NOT NULL;\n'
            (root / 'corpus/app/schema.sql').write_bytes(patched)
            export_workload(cases, root / 'corpus', root / 'base', 'base')
            export_workload(cases, root / 'corpus', root / 'aligned')
            self.assertEqual((root / 'base/app/schema.sql').read_bytes(), base)
            self.assertEqual((root / 'aligned/app/schema.sql').read_bytes(), patched)
            self.assertEqual((root / 'corpus/app/schema.sql').read_bytes(), patched)
            with self.assertRaisesRegex(ValueError, 'schema domain'):
                export_workload(cases, root / 'corpus', root / 'bad', 'unknown')
        argv = ['runner', '--pg-config', '/bin/pg_config', '--audit-bin', '/bin/audit', '--workload', 'app']
        with patch.object(sys, 'argv', argv):
            self.assertEqual(parse_workload_args().workload, ['app'])
        with patch.object(sys, 'argv', argv[:-1] + ['../app']), patch('sys.stderr'):
            with self.assertRaises(SystemExit):
                parse_workload_args()

    def test_rule_effects_keep_work_local_benefits_and_unknowns_separate(self) -> None:
        common = {'experiment': 'e', 'group': 1, 'group_expression': 9, 'optimization_context': 0,
                  'optimization_request': 0, 'search_stage': 0, 'memo_version': 10,
                  'preceding_rule_candidates': 2, 'status': 'costed', 'cost_kind': 'computed',
                  'operator': 'CPhysicalTableScan', 'origin_group': 1, 'origin_expression': 7}
        costs = [{**common, 'sequence': 1, 'cost': 10, 'origin_group': 2},
                 {**common, 'sequence': 2, 'cost': 5, 'context_best_cost_at_event': 10},
                 {**common, 'sequence': 3, 'cost': 12, 'context_best_cost_at_event': 5}]
        lifecycle = [{'status': 'retained_new', 'candidate_sequence': 1},
                     {'status': 'best_updated', 'candidate_sequence': 1},
                     {'status': 'retained_new', 'candidate_sequence': 2},
                     {'status': 'best_updated', 'candidate_sequence': 2, 'previous_candidate_sequence': 1},
                     {'status': 'discarded', 'candidate_sequence': 3, 'previous_candidate_sequence': 2},
                     {'status': 'selected_plan', 'candidate_sequence': 2, 'operator': 'CPhysicalTableScan',
                      'cost': 5, 'plan_node': 1, 'parent_plan_node': 0}]
        lifecycle = [{**e, 'sequence': i, 'experiment': 'e', 'group': 1, 'optimization_context': 0}
                     for i, e in enumerate(lifecycle, 1)]
        run = {'plan_rc': 0, 'rows_rc': 0, 'optimizer': 'pg_orca', 'cost_events': costs,
               'cost_lifecycle_events': lifecycle, 'experiment_outcomes': [{'experiment': 'e', 'stats_targets': [],
               'cost_trace_version': 1, 'cost_candidates': 3, 'rule_candidates': 2,
               'cost_lifecycle_version': 1, 'cost_lifecycle_events': 6}]}
        rejected = {'rule_hash': 'r', 'status': 'match_rejected', 'match_us': 2, 'constraint_us': 0,
                    'instantiate_us': 0, 'direct_insertions': None, 'memo_outcome': None}
        ready = {**rejected, 'status': 'ready_cbo', 'instantiate_us': 7, 'direct_insertions': 3,
                 'memo_outcome': {'status': 'memo_inserted', 'group': 1, 'group_expression': 7}}
        audit = {'complete': True, 'exclusions': [], 'rows': [rejected, ready]}
        result = rule_effects(run, audit, [{'src_rule': 'r', 'dst_rule': 'other'}])
        self.assertTrue(result['complete'], result['exclusions'])
        row = result['rules'][0]
        self.assertEqual(row['evaluation_us'], 11)
        self.assertEqual(row['nonready_evaluation_us'], 2)
        self.assertEqual(row['cost_sequences'], [2, 3])  # Same expression ID in another group is not owned.
        self.assertEqual([c['status'] for c in row['comparisons']], ['improved', 'worse'])
        self.assertEqual(row['comparisons'][0]['relative_reduction'], .5)
        self.assertTrue(row['comparisons'][0]['became_best'])
        self.assertFalse(row['comparisons'][1]['became_best'])
        self.assertEqual(row['lifecycle_status_counts']['selected_plan'], 1)
        self.assertEqual(row['outgoing_consumptions'], {'other': 1})
        del costs[1]['context_best_cost_at_event']
        comparison = rule_effects(run, audit, [])['rules'][0]['comparisons'][0]
        self.assertEqual(comparison['status'], 'no_incumbent')
        self.assertIsNone(comparison['relative_reduction'])
        costs[1]['context_best_cost_at_event'] = 5 + 1e-10
        self.assertEqual(rule_effects(run, audit, [])['rules'][0]['comparisons'][0]['status'],
                         'equal_at_trace_precision')
        lifecycle.pop()
        partial = rule_effects(run, audit, [])
        self.assertFalse(partial['complete'])
        self.assertEqual(partial['rules'], [])  # Incomplete evidence is not an observed zero benefit.

    def test_rule_condition_rates_balance_queries_and_preserve_unknowns(self) -> None:
        rejected = {'rule_hash': 'r', 'status': 'match_rejected', 'evaluated': True,
                    'match_us': 1, 'constraint_us': 0, 'instantiate_us': 0,
                    'input_context': {'capture': 'before_evaluation', 'scope': 'source_before_match_view',
                                      'root': {'stats_source': 'missing', 'rows': None},
                                      'source_shape': {'complete': True, 'pattern_nodes': 0, 'nodes': 7, 'depth': 3}}}
        ready = {**rejected, 'status': 'ready_cbo', 'instantiate_us': 20, 'direct_insertions': 3}
        a, available = query_cells([rejected] * 99, 'a:1', 'a', True)
        b, _ = query_cells([ready], 'b:1', 'b', True)
        partial, _ = query_cells([ready], 'c:1', 'c', False)
        points = aggregate_cells(a + b + partial)
        point = next(p for p in points if p['complete'] and p['axis'] == 'nodes')
        self.assertEqual(point['band'], 4)
        self.assertEqual(point['metrics']['ready_rate']['query_mean'], .5)
        self.assertEqual(point['metrics']['ready_rate']['pooled'], .01)
        self.assertEqual(point['metrics']['construction_us']['query_mean'], 20)
        self.assertEqual(point['metrics']['construction_us']['queries'], 1)
        self.assertEqual(point['metrics']['memo_growth']['query_mean'], 1.5)
        self.assertEqual(available['root_rows_available'], 0)
        unknown = {**rejected, 'input_context': {**rejected['input_context'],
                    'source_shape': {'complete': False, 'nodes': 7, 'depth': 3, 'pattern_nodes': 0}}}
        self.assertIsNone(condition_bins(unknown)[0]['nodes'])
        after = {**rejected, 'input_context': {**rejected['input_context'], 'capture': 'after_evaluation'}}
        self.assertIsNone(condition_bins(after)[0]['nodes'])
        unresolved, _ = query_cells([{**ready, 'direct_insertions': None}], 'd:1', 'd', False)
        self.assertIsNone(aggregate_cells(unresolved)[0]['metrics']['memo_growth'])

    def test_mysql_function_lowering_preserves_date_and_aggregate_structure(self) -> None:
        sql, _ = translate_query("SELECT datediff(a,b), to_days(a), "
                                 "group_concat(DISTINCT id SEPARATOR ';'), group_concat(id ORDER BY id), "
                                 "concat('2019-07-08', ' 00:00:00'), concat(a, NULL), ?", "mysql")
        self.assertIn('(CAST("a" AS DATE) - CAST("b" AS DATE))', sql)
        self.assertIn("CAST('0001-01-01' AS DATE) + 366", sql)
        self.assertIn('STRING_AGG(DISTINCT CAST("id" AS TEXT)', sql)
        self.assertIn('ORDER BY "id"', sql)
        self.assertIn("'2019-07-08 00:00:00'", sql)
        self.assertIn('NULL', sql)
        self.assertIn('$1', sql)
        self.assertNotIn('0000-01-01', sql)
        postgres, _ = translate_query("SELECT age(a,b)", "postgres")
        self.assertIn('AGE', postgres)
        with self.assertRaisesRegex(ValueError, 'typed order normalization'):
            translate_query('SELECT group_concat(DISTINCT id ORDER BY id)', 'mysql')
        source = "SELECT DATEDIFF('2007-12-31 23:59:59','2007-12-30') AS delta, " \
                 "TO_DAYS('2007-10-07') AS day_no, TO_DAYS(NULL) IS NULL AS null_day, " \
                 "DATEDIFF('2000-02-28','2000-03-01') AS leap_delta, " \
                 "GROUP_CONCAT(k ORDER BY k SEPARATOR ';') AS ids FROM dsl_eq_left " \
                 "WHERE CONCAT('2019-07-08',' 00:00:00') = '2019-07-08 00:00:00'"
        self.assertEqual(translate_query(source, 'mysql')[0] + ';\n',
                         (SCRIPT_DIR / 'e2e/sql/mysql_function_translation.sql').read_text())

    def test_mysql_current_date_translation_uses_statement_time(self) -> None:
        for function in ('curdate()', 'CURRENT_DATE()', 'CURRENT_DATE'):
            sql, _ = translate_query('SELECT ' + function, 'mysql')
            self.assertEqual(sql, 'SELECT CAST(STATEMENT_TIMESTAMP() AS DATE)')
        for source in ('SELECT CURDATE() + INTERVAL 1 DAY', 'SELECT INTERVAL 1 DAY + CURDATE()',
                       'SELECT CURDATE() - INTERVAL 1 SECOND'):
            sql, _ = translate_query(source, 'mysql')
            self.assertIn('STATEMENT_TIMESTAMP()', sql)
            self.assertNotIn('CURDATE', sql)
        for source in ('SELECT CURDATE(1)', 'SELECT CURDATE() + 1', 'SELECT (CURDATE()) * 1'):
            with self.assertRaises(ValueError):
                translate_query(source, 'mysql')
        self.assertEqual(translate_query('SELECT CURRENT_DATE', 'postgres')[0], 'SELECT CURRENT_DATE')
        root = SCRIPT_DIR / 'corpus/pybbs'
        self.assertEqual(translate_query((root / 'source.sql').read_text().splitlines()[65], 'mysql')[0],
                         (root / 'cases.sql').read_text().splitlines()[65])

    def test_whole_policy_pilot_keeps_failures_and_excludes_unencoded_domains(self) -> None:
        from copy import deepcopy
        from ml_orca.training.train_policy_baseline import baseline_exclusions
        record = {'admission': {'feature_integrity_verified': True, 'feature_exclusions': [],
                                'model_training_eligible': False},
                  'inputs': {'stats_experiment_document': None, 'candidate_policy': [{'placement': 'cbo'}]},
                  'response': {'status': 'complete', 'planning_ms_median': 1., 'execution_ms_median': 0.,
                               'exclusions': []}}
        original = deepcopy(record)
        self.assertEqual(baseline_exclusions(record), [])
        self.assertEqual(record, original)  # Global training admission is never rewritten.
        for field, value, error in (
            ('status', 'incomplete', 'incomplete_response'),
            ('execution_ms_median', None, 'invalid_response_execution_ms_median'),
            ('planning_ms_median', float('nan'), 'invalid_response_planning_ms_median')):
            changed = deepcopy(record)
            changed['response'][field] = value
            self.assertIn(error, baseline_exclusions(changed))
        record['inputs']['stats_experiment_document'] = 'discover: true'
        self.assertIn('intervention_channel_not_encoded', baseline_exclusions(record))
        record['inputs']['candidate_policy'][0]['placement'] = 'rbo'
        self.assertIn('outside_fixed_cbo_action_domain', baseline_exclusions(record))
        record['admission']['feature_integrity_verified'] = False
        self.assertIn('input_integrity_unverified', baseline_exclusions(record))

    def test_policy_training_catalogs_can_vary_but_unencoded_environment_cannot(self) -> None:
        from copy import deepcopy
        from ml_orca.training.train_policy_baseline import measurement_environment
        artifacts = {k: {'size': 17, 'crc32': '1234abcd', 'path': '/old/' + k}
                     for k in ('postgres', 'pg_orca', 'rule_audit', 'rules', 'runner')}
        comparison = {'artifact_provenance': {'before_server_start': artifacts}}
        context = {'catalog': {'settings': {'search_path': 'public', 'work_mem': '4096'},
                               'relations': [{'oid': 1, 'estimated_rows': 10}]},
                   'settings_sql': {'default': "SET pg_orca.dsl_rule_policy_path='/tmp/p.policy';\n"
                                    "SET pg_orca.enable_dphyper=on;\n"}}
        expected = measurement_environment(context, comparison, 'default')
        changed = deepcopy(context)
        changed['catalog']['relations'] = [{'oid': 25, 'estimated_rows': 90000}]
        changed['catalog']['captured_at'] = 'different capture time'
        changed['settings_sql']['default'] = changed['settings_sql']['default'].replace('/tmp/p.policy', '/new/q.policy')
        self.assertEqual(expected, measurement_environment(changed, comparison, 'default'))
        changed['catalog']['settings']['work_mem'] = '8192'
        self.assertNotEqual(expected, measurement_environment(changed, comparison, 'default'))
        changed = deepcopy(context)
        changed['settings_sql']['default'] += "DO $$ BEGIN PERFORM disable_xform('CXformX'); END $$;\n"
        self.assertNotEqual(expected, measurement_environment(changed, comparison, 'default'))
        other = deepcopy(comparison)
        other['artifact_provenance']['before_server_start']['pg_orca']['crc32'] = 'abcdef01'
        self.assertNotEqual(expected, measurement_environment(context, other, 'default'))
        changed['settings_sql']['default'] += "SET pg_orca.dsl_rule_policy_path='second.policy';\n"
        with self.assertRaisesRegex(ValueError, 'one explicitly resolved policy'):
            measurement_environment(changed, comparison, 'default')

    def test_whole_policy_selection_uses_predictions_and_keeps_failed_denominator(self) -> None:
        from copy import deepcopy
        from ml_orca.training.train_policy_baseline import selection_metrics
        records, predictions = [], []
        for query, observed in (('q1', (10., 20.)), ('q2', (100., 20.)), ('failed', (1., 1.))):
            for arm, time in zip(('a', 'b'), observed):
                unit = {'query': query, 'policy': arm}
                failed = query == 'failed' and arm == 'b'
                records.append({'unit': unit, 'pilot': {'split': 'validation',
                    'exclusions': ['failure'] if failed else []}, 'response': {
                    'status': 'incomplete' if failed else 'complete', 'timing_samples': [
                        {'phase': 'measurement', 'status': 'ok', 'comparison_exclusions': [],
                         'optimizer': 'pg_orca', 'planning_ms': time, 'execution_ms': 1.}]}})
                if not failed:
                    predictions.append({'unit': unit, 'split': 'validation',
                        'predicted_log1p_ms': [math.log1p(1. if arm == 'a' else 2.), 0.],
                        'training_policy_constant': [math.log1p(2. if arm == 'a' else 1.), 0.]})
        original = deepcopy(records)
        result = selection_metrics(predictions, records, 'validation')
        self.assertEqual((result['assigned_queries'], result['paired_queries']), (3, 2))
        self.assertEqual(result['best_measured_fixed_policy'], 'b')
        self.assertEqual(result['selectors']['model']['policy'], 'a')
        self.assertEqual(result['selectors']['model']['empirical_regret_ms'], 70.)
        self.assertEqual(result['selectors']['training_policy_constant']['empirical_regret_ms'], 0.)
        self.assertEqual(records, original)
        self.assertEqual(selection_metrics(predictions, records, 'test')['assigned_queries'], 0)
        with self.assertRaisesRegex(ValueError, 'duplicate policy prediction'):
            selection_metrics(predictions + predictions[:1], records, 'validation')
        missing = selection_metrics(predictions[1:], records, 'validation')
        self.assertEqual(missing['paired_queries'], 1)
        broken = deepcopy(predictions)
        broken[0]['predicted_log1p_ms'][0] = float('nan')
        with self.assertRaisesRegex(ValueError, 'invalid time prediction'):
            selection_metrics(broken, records, 'validation')
        # Joint median, not the sum of two marginal medians.
        record = deepcopy(records[0])
        samples = record['response']['timing_samples']
        template = samples[0]
        samples[:] = [dict(template, planning_ms=p, execution_ms=e)
                      for p, e in ((0., 10.), (10., 0.), (11., 11.))]
        joint = selection_metrics(predictions[:2], [record, records[1]], 'validation')
        self.assertEqual(joint['policy_totals']['a']['observed_ms'], 10.)
        planning = selection_metrics(predictions, records, 'validation', 'planning')
        changed = deepcopy(records)
        changed_predictions = deepcopy(predictions)
        for item in changed:
            for sample in item['response']['timing_samples']:
                sample['execution_ms'] = 1000000.
        for item in changed_predictions:
            item['predicted_log1p_ms'][1] = 100.
            item['training_policy_constant'][1] = 100.
        self.assertEqual(planning, selection_metrics(changed_predictions, changed, 'validation', 'planning'))
        self.assertEqual(planning['policy_totals']['a']['observed_ms'], 110.)
        self.assertEqual(planning['objective'], 'equal_query_sum_of_median_planning_ms')
        with self.assertRaisesRegex(ValueError, 'unknown prediction objective'):
            selection_metrics(predictions, records, 'validation', 'other')

    def test_plan_comparison_ignores_execution_metrics_but_keeps_optimizer_choices(self) -> None:
        baseline = {"Node Type": "Hash Join", "Actual Rows": 20, "Shared Hit Blocks": 3,
                    "Hash Cond": "a.id = b.id", "Plans": [{"Node Type": "Hash", "Hash Buckets": 1024,
                        "Original Hash Buckets": 1024, "Peak Memory Usage": 10,
                        "Plans": [{"Node Type": "Seq Scan", "Relation Name": "b"}]}]}
        changed = json.loads(json.dumps(baseline))
        changed.update({"Actual Rows": 30, "Shared Hit Blocks": 8})
        changed["Plans"][0].update({"Hash Buckets": 2048, "Original Hash Buckets": 2048, "Peak Memory Usage": 20})
        self.assertEqual(plan_difference(baseline, changed), "identical")
        self.assertEqual(baseline["Plans"][0]["Hash Buckets"], 1024)
        changed["Hash Cond"] = "a.other = b.id"
        self.assertEqual(plan_difference(baseline, changed), "expression_or_property")
        changed["Node Type"] = "Nested Loop"
        self.assertEqual(plan_difference(baseline, changed), "physical_shape")
        self.assertEqual(plan_difference(None, changed), "plan_error")

    def test_search_checks_use_actual_bounds_and_validate_prior_cost_references(self) -> None:
        candidate = {"experiment": "e", "sequence": 1, "group": 1, "group_expression": 2,
                     "optimization_context": 0, "optimization_request": 0, "search_stage": 0,
                     "memo_version": 10, "preceding_rule_candidates": 0,
                     "status": "costed", "cost_kind": "computed", "cost": 10}
        check = {"experiment": "e", "sequence": 1, "check": "prune", "status": "pruned",
                 "preceding_rule_candidates": 0, "preceding_cost_candidates": 1,
                 "incumbent_candidate": 1, "incumbent_cost": 10, "lower_bound": 12}
        run = {"optimizer": "pg_orca", "plan_rc": 0, "rows_rc": 0, "cost_events": [candidate],
               "search_checks": [check], "experiment_outcomes": [{"experiment": "e", "stats_targets": [],
                   "cost_trace_version": 1, "cost_candidates": 1, "rule_candidates": 0,
                   "search_check_version": 1, "search_checks": 1}]}
        report = search_check_evidence(run)
        self.assertTrue(report["complete"], report["exclusions"])
        self.assertEqual(report["margins"][0]["relative_margin"], 0.2)
        check["status"] = "bound_not_worse"
        self.assertIn("contradictory_pruning_comparison", search_check_evidence(run)["exclusions"])
        check["lower_bound"] = 10
        self.assertTrue(search_check_evidence(run)["margins"][0]["near_display_precision"])
        check["incumbent_candidate"] = 2
        self.assertIn("unresolved_search_check_cost_reference", search_check_evidence(run)["exclusions"])
        check["incumbent_candidate"] = 1
        check["incumbent_cost"] = None
        self.assertIn("invalid_pruning_comparison", search_check_evidence(run)["exclusions"])
        check.update(incumbent_cost=0, lower_bound=0)
        candidate["cost"] = 0
        self.assertIsNone(search_check_evidence(run)["margins"][0]["relative_margin"])
        run["search_checks"] = []
        self.assertIn("search_check_count_mismatch", search_check_evidence(run)["exclusions"])

    def test_cost_lifecycle_tracks_exact_retention_replacement_and_selected_identity(self) -> None:
        candidate = {"experiment": "e", "group": 1, "group_expression": 2, "operator": "CPhysicalScan",
                     "optimization_context": 0, "optimization_request": 0, "search_stage": 0,
                     "memo_version": 10, "preceding_rule_candidates": 0, "status": "costed", "cost_kind": "computed"}
        lifecycle = [
            {"status": "retained_new", "candidate_sequence": 1, "previous_candidate_sequence": 0},
            {"status": "best_updated", "candidate_sequence": 1, "previous_candidate_sequence": 0},
            {"status": "retained_replacement", "candidate_sequence": 2, "previous_candidate_sequence": 1},
            {"status": "best_updated", "candidate_sequence": 2, "previous_candidate_sequence": 1},
            {"status": "selected_plan", "candidate_sequence": 2, "operator": "CPhysicalScan", "cost": 3,
             "plan_node": 1, "parent_plan_node": 0}]
        events = [{**e, "sequence": i + 1, "experiment": "e", "group": 1, "optimization_context": 0}
                  for i, e in enumerate(lifecycle)]
        run = {"optimizer": "pg_orca", "plan_rc": 0, "rows_rc": 0, "cost_lifecycle_events": events,
               "cost_events": [{**candidate, "sequence": 1, "cost": 5}, {**candidate, "sequence": 2, "cost": 3}],
               "experiment_outcomes": [{"experiment": "e", "stats_targets": [], "cost_trace_version": 1,
                    "cost_candidates": 2, "rule_candidates": 0, "cost_lifecycle_version": 1, "cost_lifecycle_events": 5}]}
        report = cost_lifecycle_evidence(run)
        self.assertTrue(report["complete"], report["exclusions"])
        self.assertEqual(report["ever_best_candidates"], 2)
        self.assertEqual(report["selected_distinct_candidates"], 1)
        self.assertEqual(report["retained_without_observed_replacement"], 1)
        child = {"group": 1, "optimization_context": 0, "cost_candidate_sequence": 1}
        run["cost_events"][1]["child_contexts"] = [child]
        self.assertEqual(len(cost_lifecycle_evidence(run)["cost_child_links"]), 1)
        child["cost_candidate_sequence"] = 99
        self.assertIn("unresolved_costed_child_reference", cost_lifecycle_evidence(run)["exclusions"])
        run["cost_events"][1].pop("child_contexts")
        events[-1]["cost"] = None
        self.assertIn("selected_candidate_mismatch", cost_lifecycle_evidence(run)["exclusions"])
        events[-1]["cost"] = 3
        events[-1]["candidate_sequence"] = 1
        self.assertIn("selected_candidate_not_retained_and_costed", cost_lifecycle_evidence(run)["exclusions"])
        events[-1]["candidate_sequence"] = 0  # Unsupported extraction must not guess a candidate.
        self.assertIn("unresolved_cost_lifecycle_reference", cost_lifecycle_evidence(run)["exclusions"])
        events[-1]["candidate_sequence"] = 2
        events[3]["previous_candidate_sequence"] = 0
        self.assertIn("inconsistent_best_update", cost_lifecycle_evidence(run)["exclusions"])
        run["cost_lifecycle_events"] = events[:2]
        self.assertIn("missing_retention_decisions", cost_lifecycle_evidence(run)["exclusions"])
        self.assertIn("cost_lifecycle_count_mismatch", cost_lifecycle_evidence(run)["exclusions"])
        self.assertIn("missing_selected_physical_plan", cost_lifecycle_evidence(run)["exclusions"])

    def test_cost_event_audit_separates_computed_cost_pruning_and_incomplete_traces(self) -> None:
        event = {"kind": "cost_candidate", "experiment": "e", "sequence": 1, "group": 4,
                 "group_expression": 2, "optimization_context": 0, "optimization_request": 0,
                 "search_stage": 0, "memo_version": 10, "preceding_rule_candidates": 3,
                 "status": "costed", "cost": 4.5, "cost_kind": "computed", "rows": 0}
        run = {"optimizer": "pg_orca", "plan_rc": 0, "rows_rc": 0,
               "experiment_outcomes": [{"experiment": "e", "stats_targets": [], "cost_trace_version": 1,
                                        "cost_candidates": 1, "rule_candidates": 3}],
               "cost_events": [event], "stats_events": [{"group": 4}]}
        report = cost_evidence(run)
        self.assertTrue(report["complete"], report["exclusions"])
        self.assertEqual(report["costed_with_rows"], 1)
        self.assertEqual(report["events_in_observed_stats_group"], 1)
        event.update(status="pruned", cost_kind="lower_bound")
        self.assertTrue(cost_evidence(run)["complete"])
        self.assertEqual(cost_evidence(run)["costed_with_rows"], 0)
        event["cost_kind"] = "computed"
        self.assertIn("invalid_cost_or_bound", cost_evidence(run)["exclusions"])
        event.update(cost_kind="lower_bound", preceding_rule_candidates=4, sequence=2)
        self.assertIn("invalid_candidate_watermark", cost_evidence(run)["exclusions"])
        self.assertIn("cost_sequence_gap_or_duplicate", cost_evidence(run)["exclusions"])
        run["cost_events"] = []
        self.assertIn("cost_count_mismatch", cost_evidence(run)["exclusions"])
        run["experiment_outcomes"][0].pop("cost_trace_version")
        self.assertIn("cost_trace_version_missing", cost_evidence(run)["exclusions"])
        run.update(plan_rc=124)
        self.assertIn("unsuccessful_experiment", cost_evidence(run)["exclusions"])

    def test_candidate_state_keeps_time_provenance_and_missing_statistics_separate(self) -> None:
        node = {"operator": "CLogicalGet", "arity": 0, "stats_source": "memo_group",
                "rows": 0, "empty": True, "reference_key": "query-local"}
        row = {"evaluated": True, "group": 5, "memo_version": 10, "status": "ready_cbo",
               "binding_context": {"symbols": [{"kind": "table", "symbol_index": 4,
                                                   "memo_group": 2, "memo_group_expression": 1}]},
               "input_context": {"capture": "before_evaluation", "scope": "source_before_match_view",
                   "root": node, "children": [{"position": 1, "node": node}],
                   "relational_children": 1, "omitted_children": 0,
                   "source_shape": {"complete": True, "pattern_nodes": 0}}}
        state = candidate_state(row)
        self.assertEqual(state["provenance"]["bound_table_memo"], [{"symbol_index": 4,
            "memo_group": 2, "memo_group_expression": 1}])
        self.assertTrue(state["features"]["root"]["rows_available"])
        self.assertEqual(state["features"]["root"]["rows"], 0)
        self.assertNotIn("reference_key", state["features"]["root"])
        node.update(memo_group_expressions=7, logical_properties={"source": "complete_memo_group",
                    "output_columns": 2, "outer_columns": 0, "not_null_columns": 1,
                    "key_count": 1, "join_depth": 1, "ignored_column_id": 99})
        state = candidate_state(row)
        self.assertEqual(state["features"]["root"]["memo_group_expressions"], 7)
        self.assertEqual(state["features"]["root"]["logical_properties"]["key_count"], 1)
        self.assertNotIn("ignored_column_id", state["features"]["root"]["logical_properties"])
        changed = {**row, "group": 99, "memo_version": 100, "status": "match_rejected", "binding_context": {}}
        self.assertEqual(candidate_state(changed)["features"], state["features"])
        self.assertNotEqual(candidate_state(changed)["provenance"], state["provenance"])
        self.assertEqual(state_coverage([row])["all_relational_child_rows_available"], 1)
        row["input_context"]["omitted_children"] = 1
        self.assertEqual(state_coverage([row])["all_relational_child_rows_available"], 0)
        node["stats_source"] = "missing"
        self.assertIsNone(candidate_state(row)["features"]["root"]["rows"])
        node["stats_source"] = "expression"
        for invalid in (None, -1, float("nan"), float("inf"), True):
            node["rows"] = invalid
            self.assertFalse(candidate_state(row)["features"]["root"]["rows_available"])
        node["rows"] = 42
        for change in ({"evaluated": False}, {"context_resolution_errors": ["input_context"]},
                       {"input_context": {**row["input_context"], "capture": "after_evaluation"}}):
            invalid = {**row, **change}
            self.assertFalse(candidate_state(invalid)["captured"])
            self.assertIsNone(candidate_state(invalid)["features"]["root"]["rows"])
        self.assertEqual(state_coverage([])["captured"], 0)

    def test_context_availability_distinguishes_metadata_missing_and_zero(self) -> None:
        node = {"stats_source": "missing", "memo_group_expressions": 0,
                "logical_properties": {"source": "complete_memo_group", "output_columns": 0,
                    "outer_columns": 0, "not_null_columns": 0, "key_count": 0, "join_depth": 0}}
        row = {"evaluated": True, "input_context": {
            "capture": "before_evaluation", "scope": "source_before_match_view", "root": node,
            "children": [{"position": 0, "node": {"stats_source": "expression", "rows": 0}}],
            "relational_children": 2, "omitted_children": 1}}
        coverage = state_coverage([row, {**row, "evaluated": False}])
        self.assertEqual((coverage["attempts"], coverage["captured"]), (2, 1))
        self.assertEqual(coverage["node_availability"]["root"], {
            "observed_nodes": 1, "rows_available": 0, "logical_properties_available": 1,
            "memo_group_expressions_available": 1, "stats_sources": {"missing": 1}})
        self.assertEqual(coverage["node_availability"]["observed_relational_children"], {
            "observed_nodes": 1, "rows_available": 1, "logical_properties_available": 0,
            "memo_group_expressions_available": 0, "stats_sources": {"expression": 1}})
        self.assertEqual(coverage["all_relational_child_rows_available"], 0)
        node["logical_properties"]["source"] = "after_evaluation"
        self.assertEqual(state_coverage([row])["node_availability"]["root"]["logical_properties_available"], 0)
        self.assertEqual(state_coverage([])["node_availability"]["root"]["observed_nodes"], 0)

    def test_shape_features_separate_pre_input_from_bound_predicate_and_unknowns(self) -> None:
        shape = {"complete": True, "pattern_nodes": 0, "nodes": 3, "depth": 2,
                 "operators": {"CScalarSubqueryExists": 1}}
        predicate = {"kind": "predicate", "bound": True, "derived": False,
                     "shape": {**shape, "operators": {"CScalarCmp": 1}}}
        table = {"symbol_index": 3, "kind": "table", "bound": True, "derived": False,
                 "shape": shape, "stats_source": "memo_group", "rows": 42}
        row = {"input_context": {"capture": "before_evaluation", "source_shape": shape},
               "binding_context": {"capture": "after_evaluation", "scope": "source_table_predicate_symbols",
                                   "omitted_symbols": 0, "symbols": [predicate, table]}}
        self.assertEqual(binding_shape_features(row), {"source_subqueries": "CScalarSubqueryExists",
            "bound_predicate_subqueries": "no_subquery", "bound_predicate_structure": "nonconstant_shape",
            "bound_table_nodes": 3, "bound_table_depth": 2,
            "bound_table_statistics": [{"symbol_index": 3,
                                         "stats_source": "memo_group", "rows": 42}]})
        predicate["shape"]["operators"] = {"CScalarConst": 1}
        self.assertEqual(binding_shape_features(row)["bound_predicate_structure"], "constant_only")
        predicate["shape"]["complete"] = False
        self.assertEqual(binding_shape_features(row)["bound_predicate_structure"], "unknown")
        predicate["shape"]["complete"] = True
        shape["pattern_nodes"] = 1
        self.assertEqual(binding_shape_features(row)["source_subqueries"], "unknown")
        self.assertIsNone(binding_shape_features(row)["bound_table_nodes"])
        shape["pattern_nodes"] = 0
        shape["complete"] = False
        self.assertEqual(binding_shape_features(row)["source_subqueries"], "unknown")
        predicate["derived"] = True
        self.assertEqual(binding_shape_features(row)["bound_predicate_subqueries"], "derived")
        self.assertEqual(binding_shape_features(row)["bound_predicate_structure"], "unknown")
        predicate["bound"] = False
        self.assertEqual(binding_shape_features(row)["bound_predicate_subqueries"], "unbound")
        row["binding_context"]["omitted_symbols"] = 1
        self.assertEqual(binding_shape_features(row)["bound_predicate_subqueries"], "unknown")
        self.assertEqual(binding_shape_features({})["source_subqueries"], "unknown")

    def test_candidate_context_encoding_is_lossless_and_missing_references_visible(self) -> None:
        definition = {"kind": "candidate_context", "field": "input_context", "context_id": 1,
                      "value": {"capture": "before_evaluation", "root": {"rows": None}}}
        candidate = {"kind": "rule_candidate", "input_context_id": 1}
        encode = lambda rows: "\n".join("DSL_TRACE " + json.dumps(r) for r in rows)
        decoded = trace_records(encode([definition, candidate, candidate]))
        self.assertEqual(decoded[1]["input_context"], definition["value"])
        # Buffered GPOS entries and per-entry PostgreSQL LOG messages must
        # decode identically, including unrelated messages between entries.
        streamed = '\nWARNING: unrelated message\n'.join(
            'LOG:  2026-09-09,THD000,TRACE,"DSL_TRACE ' + json.dumps(row) + '",'
            for row in [definition, candidate, candidate])
        self.assertEqual(trace_records(streamed), decoded)
        decoded[1]["input_context"]["root"]["rows"] = 3
        self.assertIsNone(decoded[2]["input_context"]["root"]["rows"])
        self.assertEqual(trace_records(encode([candidate]))[0]["context_resolution_errors"], ["input_context"])
        changed = {**definition, "value": {"root": {"rows": 42}}}
        with self.assertRaisesRegex(ValueError, "conflicting"):
            trace_records(encode([definition, changed]))
        decoded = trace_records(encode([definition, candidate, {"kind": "experiment_outcome"}, changed, candidate]))
        self.assertEqual(decoded[-1]["input_context"]["root"]["rows"], 42)
        edge = {"kind": "rule_edge", "src_rule": "a", "dst_rule": "b"}
        mixed = encode([candidate, edge, edge])
        self.assertEqual(trace_kind_count(mixed, "rule_edge"), 2)
        self.assertEqual(trace_records(mixed, {"rule_edge"}), [
            {**candidate, "context_resolution_errors": ["input_context"]}])
        batch = {"kind": "rule_edge_batch", "engine": "pgorca", "scheduler": "cbo",
                 "schema_version": 1, "dst_rule": "b", "candidate_status": "ready_cbo",
                 "dst_candidate_sequence": 3, "edges": [
                     ["a", "r/0", "r", 1, 1, 2, 4, "memo_consumes", "memo_inserted"],
                     ["c", "r", "r/1", 2, 2, 5, 6, "input_exposes", "memo_rehashed"]]}
        batched = encode([batch])
        edges = trace_records(batched)
        self.assertEqual(trace_kind_count(batched, "rule_edge"), 2)
        self.assertEqual(trace_records(batched, {"rule_edge"}), [])
        self.assertEqual([edge["binding_edge_sequence"] for edge in edges], [1, 2])
        self.assertEqual(edges[0]["relation"], "memo_consumes")
        self.assertEqual(edges[1]["relation"], "input_exposes")
        self.assertEqual(edges[0]["dst_source_path"], "r")
        self.assertIsNone(edges[1]["dst_source_path"])
        batch2 = {"kind": "rule_edge_batch", "engine": "pgorca", "scheduler": "cbo",
                  "schema_version": 2, "edges": [
                      ["a", "b", "r/0", "r", "ready_cbo", 3, 1, 1, 2, 4,
                       "memo_consumes", "memo_inserted"],
                      ["c", "d", "r", "r/1", "match_rejected", 4, 2, 2, 5, 6,
                       "input_exposes", "memo_rehashed"]]}
        edges2 = trace_records(encode([batch2]))
        self.assertEqual(trace_kind_count(encode([batch2]), "rule_edge"), 2)
        self.assertEqual([edge["dst_rule"] for edge in edges2], ["b", "d"])
        self.assertEqual(edges2[1]["relation"], "binding_observed")
        dictionary = [{"kind": "rule_candidate", "rule_id": 7, "rule_hash": "a"},
                      {"kind": "rule_candidate", "rule_id": 8, "rule_hash": "b"}]
        batch3 = {"kind": "rule_edge_batch", "engine": "pgorca", "scheduler": "cbo",
                  "schema_version": 3, "edges": [
                      [7, 8, "r", "r/1", 1, 3, 1, 1, 2, 4, 0, 2]]}
        edge3 = trace_records(encode([*dictionary, batch3]))[-1]
        self.assertEqual(trace_kind_count(encode([batch3]), "rule_edge"), 1)
        self.assertEqual((edge3["src_rule"], edge3["dst_rule"], edge3["candidate_status"],
                          edge3["producer_relation"], edge3["producer_outcome"]),
                         ("a", "b", "constraint_rejected", "memo_consumes", "memo_rehashed"))
        budget = trace_records(encode([*dictionary, {**batch3, "edges": [
            [7, 8, "r", "r", 6, 3, 1, 2, 2, 4, 1, 0]]}]))[-1]
        self.assertEqual((budget["candidate_status"], budget["relation"]),
                         ("budget_skipped", "binding_observed"))
        candidate_dictionary = [
            {"kind": "rule_candidate", "sequence": 3, "rule_hash": "b", "status": "ready_cbo"},
            {"kind": "rule_candidate", "sequence": 1, "rule_hash": "a", "status": "duplicate"}]
        batch4 = {"kind": "rule_edge_batch", "engine": "pgorca", "scheduler": "cbo",
                  "schema_version": 4, "first_edge_sequence": 9,
                  "edges": [[3, 1, "r/0", "r", 2, 4, 1, 0]]}
        edge4 = trace_records(encode([*candidate_dictionary, batch4]))[-1]
        self.assertEqual((edge4["src_rule"], edge4["dst_rule"], edge4["candidate_status"],
                          edge4["binding_edge_sequence"], edge4["producer_relation"]),
                         ("a", "b", "ready_cbo", 9, "input_exposes"))
        with self.assertRaisesRegex(ValueError, "unresolved rule edge batch candidate"):
            trace_records(encode([batch4]))
        with self.assertRaisesRegex(ValueError, "unresolved rule edge batch dictionary"):
            trace_records(encode([batch3]))
        with self.assertRaisesRegex(ValueError, "batch row"):
            trace_records(encode([{**batch, "edges": [["short"]]}]))

    def test_candidate_audit_checks_full_denominators_and_exact_insertion_interval(self) -> None:
        rejected = {"kind": "rule_candidate", "experiment": "e", "sequence": 1,
                    "placement": "cbo", "rule_hash": "r", "status": "match_rejected",
                    "evaluated": True, "input_context": {"capture": "before_evaluation"},
                    "match_us": 2, "constraint_us": 0, "instantiate_us": 0}
        ready = {**rejected, "sequence": 2, "status": "ready_cbo", "constraint_us": 3, "instantiate_us": 4}
        outcome = {"kind": "rule_candidate_outcome", "experiment": "e", "candidate_sequence": 2,
                   "rule_hash": "r", "status": "memo_inserted", "memo_version_before": 4,
                   "memo_version_at_insertion_start": 10, "memo_version_after": 12}
        counters = {field: 0 for field, _, _ in STAGES.values()}
        counters.update(binding_attempts=2, match_rejected=1, generated_alternatives=1,
                        match_us=4, constraint_us=3, instantiate_us=4)
        run = {"plan_rc": 0, "rows_rc": 0, "optimizer": "pg_orca",
               "experiment_outcomes": [{"experiment": "e", "stats_targets": [],
                                        "candidate_trace_version": 2, "rule_candidates": 2}],
               "candidate_events": [rejected, ready, outcome], "dsl_observability": {"rules": {"r": counters}}}
        report = candidate_evidence(run)
        self.assertTrue(report["complete"], report["exclusions"])
        self.assertEqual(report["attempts"], 2)
        self.assertEqual(report["rows"][1]["direct_insertions"], 2)  # Not 12 - 4.
        records = [rejected, ready, outcome,
                   {"kind": "rule_summary", "rule_hash": "r", **counters},
                   {"kind": "experiment_outcome", **run["experiment_outcomes"][0]}]
        text = "\n".join("DSL_TRACE " + json.dumps(r) for r in records)
        observed = summarize_trace(text, 0, None)
        self.assertTrue(observed["complete"], observed["exclusions"])
        self.assertEqual(observed["attempts"], 2)  # No selected-plan event is required.
        self.assertEqual(observed["rule_state_coverage"], {"r": observed["state_coverage"]})
        self.assertEqual(observed["statuses"]["match_rejected"], 1)
        self.assertFalse(observed['binding_origin']['complete'])  # Legacy evidence stays legacy.
        strict = summarize_trace(text, 0, None, required_binding_version=3)
        self.assertFalse(strict['complete'])
        self.assertIn('unexpected_binding_edge_trace_version', strict['exclusions'])
        records[-1].update(binding_edge_trace_version=3, binding_origin_edges=1)
        edge = {'engine': 'pgorca', 'kind': 'rule_edge', 'scheduler': 'cbo',
                'src_rule': 'a', 'dst_rule': 'r', 'src_target_path': 'r', 'target_path': 'r',
                'dst_source_path': 'r', 'dst_binding_path': 'r', 'dst_candidate_sequence': 2,
                'candidate_status': 'ready_cbo', 'binding_edge_sequence': 1,
                'binding_group': 1, 'binding_group_expression': 1,
                'relation': 'memo_consumes', 'producer_relation': 'memo_consumes',
                'producer_outcome': 'memo_duplicate'}
        strict_text = '\n'.join('DSL_TRACE ' + json.dumps(r) for r in [*records, edge])
        strict = summarize_trace(strict_text, 0, None, required_binding_version=3)
        self.assertTrue(strict['complete'], strict['exclusions'])
        self.assertEqual(strict['edges'][0]['producer_outcome'], 'memo_duplicate')
        self.assertEqual(strict['edges'][0]['dst_memo_outcome'], 'memo_inserted')
        foreign = '\n'.join('DSL_TRACE ' + json.dumps(r)
                            for r in [*records, {**edge, 'experiment': 'other'}])
        foreign = summarize_trace(foreign, 0, None, required_binding_version=3)
        self.assertIn('binding_edge_experiment_mismatch', foreign['exclusions'])
        self.assertNotIn('dst_memo_outcome', foreign['edges'][0])
        missing_edge = summarize_trace('\n'.join('DSL_TRACE ' + json.dumps(r) for r in records),
                                       0, None, required_binding_version=3)
        self.assertTrue(missing_edge['candidate_complete'])
        self.assertFalse(missing_edge['complete'])
        self.assertIn('binding_edge_count_mismatch', missing_edge['exclusions'])
        partial = summarize_trace(text, 3, "fallback")
        self.assertFalse(partial["complete"])
        self.assertEqual(partial["attempts"], 2)  # Failed-query evidence is not discarded.
        self.assertEqual(coverage([observed, partial])["attempts"], 4)
        self.assertEqual(coverage([observed])["attempted_rules"], ["r"])
        run["candidate_events"] = [ready, outcome]
        self.assertFalse(candidate_evidence(run)["complete"])
        run["candidate_events"] = [rejected, ready]
        self.assertIn("unresolved_ready_candidate", candidate_evidence(run)["exclusions"])
        run["candidate_events"].append({**outcome, "rule_hash": "other"})
        with self.assertRaisesRegex(ValueError, "mismatched"):
            candidate_evidence(run)
        run["candidate_events"] = [rejected, ready, outcome]
        counters["match_us"] += 1
        self.assertIn("rule_timing_mismatch:r:match_us", candidate_evidence(run)["exclusions"])
        counters["match_us"] -= 1
        run["experiment_outcomes"][0]["candidate_trace_version"] = 1
        self.assertIn("candidate_trace_version_missing", candidate_evidence(run)["exclusions"])

    def test_corpus_sampling_keeps_duplicate_sql_and_line_identity(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            app = root / "app"
            app.mkdir()
            (app / "schema.sql").write_text("CREATE TABLE t (a int);")
            (app / "cases.sql").write_text("SELECT 1\n\nSELECT 1\nSELECT 2\n")
            sampled = select_cases(root, 2, 7)
            self.assertEqual(sampled, select_cases(root, 2, 7))
            self.assertEqual(sampled[0]["population"], 3)
            rest = select_cases(root, 2, 7, offset=2)[0]["cases"]
            self.assertFalse({c["case_id"] for c in rest} & {c["case_id"] for c in sampled[0]["cases"]})
            full = select_cases(root, 0, 7)[0]["cases"]
            self.assertEqual({c["case_id"] for c in full}, {"app:1", "app:3", "app:4"})
            self.assertEqual(sum(c["query"] == "SELECT 1" for c in full), 2)

    def test_corpus_parameter_free_sampling_defines_eligible_population_before_offset(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            app = root / "app"
            app.mkdir()
            (app / "schema.sql").write_text("CREATE TABLE t (a int);")
            (app / "cases.sql").write_text("SELECT $1\nSELECT '$2'\nSELECT 2\n")
            item = select_cases(root, 0, 7, parameter_free=True)[0]
            self.assertEqual(item["source_population"], 3)
            self.assertEqual(item["population"], 2)
            self.assertEqual(item["excluded_parameterized"], 1)
            self.assertEqual({case["case_id"] for case in item["cases"]}, {"app:2", "app:3"})
            first = select_cases(root, 1, 7, parameter_free=True)[0]["cases"]
            rest = select_cases(root, 1, 7, offset=1, parameter_free=True)[0]["cases"]
            self.assertFalse({case["case_id"] for case in first} & {case["case_id"] for case in rest})

    def test_history_partition_deduplicates_without_splitting_literal_families(self) -> None:
        items = [{'dataset': 'app', 'cases': [
            {'case_id': 'app:1', 'query': 'SELECT x FROM t WHERE x = 1'},
            {'case_id': 'app:2', 'query': 'SELECT x FROM t WHERE x = 1'},
            {'case_id': 'app:3', 'query': 'SELECT x FROM t WHERE x = 99'},
            {'case_id': 'app:4', 'query': 'CREATE TABLE t (x int)'}]},
            {'dataset': 'other', 'cases': [
                {'case_id': 'other:1', 'query': 'SELECT x FROM t WHERE x = 2'}]}]
        cohort = partition_history(items, 7)
        first, duplicate, variant, invalid, other = cohort['entries']
        self.assertEqual(duplicate['duplicate_of'], 'app:1')
        self.assertEqual(invalid['split'], 'parse_error')
        self.assertEqual({e['family'] for e in (first, variant, other)}, {first['family']})
        self.assertEqual({e['split'] for e in (first, variant, other)}, {first['split']})
        self.assertEqual(cohort['entries'], partition_history(items, 7)['entries'])
        self.assertEqual(sum(cohort['counts'].values()), 5)

    def test_fallback_audit_reads_lossless_compressed_trace(self) -> None:
        import gzip
        from ml_orca.collect.run_trace_corpus import orca_fallback_reason
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'q.log.gz'
            with gzip.open(path, 'wt') as stream:
                stream.write('Optimizer: pg_orca\n')
            self.assertIsNone(orca_fallback_reason(path))
            with gzip.open(path, 'wt') as stream:
                stream.write('ERROR: planning failed\n')
            self.assertIsNotNone(orca_fallback_reason(path))

    def test_history_graph_gate_rejects_missing_roots_and_counts_queries_not_edges(self) -> None:
        from copy import deepcopy
        from ml_orca.data.audit_history_corpus import graph_exclusions, audit_corpus
        graph = {'trees': [{'nodes': [{'path': 'r'}], 'root': 0}],
                 'contexts': [{'attempts': 3, 'rule_hash': 'a', 'tree': 0}],
                 'edges': [{'src_rule': 'a', 'dst_rule': 'a', 'tree': 0,
                            'root': 0, 'dst_binding_path': 'r'}],
                 'denominators': {'attempts': 3, 'observed_edges': 1,
                                  'admitted_edges': 1, 'exclusions': {}}}
        self.assertEqual(graph_exclusions(graph, {'a'}), [])
        bad = deepcopy(graph)
        bad['edges'][0]['dst_binding_path'] = 'r/99'
        self.assertIn('unresolved_actual_binding_root', graph_exclusions(bad, {'a'}))
        bad = deepcopy(graph)
        bad['denominators']['exclusions']['edge_binding_root_unobserved'] = 2
        self.assertIn('edge_binding_root_unobserved', graph_exclusions(bad, {'a'}))
        bad = deepcopy(graph)
        bad['denominators']['attempts'] = 0
        self.assertIn('invalid_graph_denominator', graph_exclusions(bad, {'a'}))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'manifest.json').write_text(json.dumps({'history_split': 'train',
                'datasets': [{'cases': [{'case_id': 'app:1', 'dataset': 'app', 'query': 'SELECT 1'}]}]}))
            with self.assertRaisesRegex(ValueError, 'unfinished'):
                audit_corpus(root)
            pending = audit_corpus(root, progress=True)
            self.assertEqual(pending['assigned_queries'], 1)
            self.assertEqual(pending['eligible_query_graphs'], 0)
            self.assertFalse(pending['minimum_training_graphs_met'])

    def test_workload_applied_sequence_excludes_candidate_events_not_repeated_applications(self) -> None:
        application = {"kind": "application", "status": "applied_rbo", "rule_hash": "target"}
        cost = {"kind": "cost_candidate", "status": "costed", "group": 7, "optimization_context": 2}
        lifecycle = {"kind": "cost_lifecycle", "status": "selected_plan", "candidate_sequence": 1}
        progress = {"kind": "optimizer_progress", "sequence": 1, "elapsed_us": 2, "cost": 3.0}
        check = {"kind": "search_check", "check": "properties", "status": "accepted"}
        edge = {"kind": "rule_edge", "src_rule": "r", "dst_rule": "s"}
        outcome = {"kind": "experiment_outcome", "binding_origin_edges": 1}
        records = [application, {**application, "kind": "rule_candidate"}, application,
                   cost, lifecycle, progress, check, edge, outcome]
        trace = "\n".join("DSL_TRACE " + json.dumps(r) for r in records)
        args = SimpleNamespace(profile_rule="target", port=1, timeout=60)
        with tempfile.TemporaryDirectory() as temporary, patch("ml_orca.collect.run_workload_comparison.psql") as execute:
            execute.side_effect = [("[]", trace, 0, 1), ("1\n", "", 0, 1)]
            result = run_mode(args, Path("psql"), Path("/tmp"), "db", "SELECT 1", Path(temporary),
                              "cbo", "replacement", [], None)
        self.assertEqual(result["applied_rule_hashes"], ["target", "target"])
        self.assertEqual(result["cost_events"], [cost])
        self.assertEqual(result["cost_lifecycle_events"], [lifecycle])
        self.assertEqual(result["optimizer_progress"], [progress])
        self.assertEqual(result["search_checks"], [check])
        self.assertNotIn("rule_edges", result)
        self.assertEqual(result["rule_edges_source"]["count"], 1)
        self.assertEqual(result["rule_edges_source"]["artifact"], "cbo.trace")
        self.assertTrue(result["rule_edges_source"]["count_complete"])
        self.assertTrue(all(call.kwargs["retry_on_server_failure"] is False for call in execute.call_args_list))

    def test_failed_workload_keeps_partial_candidates_only_in_raw_trace(self) -> None:
        candidate = {"kind": "rule_candidate", "sequence": 1, "rule_hash": "a",
                     "status": "match_rejected"}
        trace = "DSL_TRACE " + json.dumps(candidate) + "\nERROR: timeout"
        args = SimpleNamespace(profile_rule="a", port=1, timeout=60)
        with tempfile.TemporaryDirectory() as temporary, patch(
                "ml_orca.collect.run_workload_comparison.psql",
                return_value=("", trace, 124, 60000)):
            result = run_mode(args, Path("psql"), Path("/tmp"), "db", "SELECT 1",
                              Path(temporary), "cbo", "replacement", [], None)
            self.assertEqual(result["candidate_events"], [])
            self.assertEqual(result["candidate_events_source"], {
                "artifact": "cbo.trace", "format": "dsl_trace_jsonl", "candidate_count": 1,
                "expected_count": None, "count_complete": False, "embedded": False})
            self.assertIn(json.dumps(candidate), (Path(temporary) / "cbo.trace").read_text())

    def test_workload_result_count_uses_csv_records_and_preserves_failures(self) -> None:
        args = SimpleNamespace(profile_rule="target", port=1, timeout=60)
        for output, plan_rc, rows_rc, expected in (
                ("", 0, 0, 0), ("0,,\n", 0, 0, 1),
                ('"first\nsecond",1\n"",2\n', 0, 0, 2),
                ('"' + 'x' * 150000 + '"\n', 0, 0, 1),
                ("\n", 0, 0, 1), ("partial", 0, 1, None), ("", 1, 1, None)):
            with self.subTest(output=output, plan_rc=plan_rc, rows_rc=rows_rc), \
                    tempfile.TemporaryDirectory() as temporary, patch("ml_orca.collect.run_workload_comparison.psql") as execute:
                message = "COPY ERROR" if rows_rc else ""
                execute.side_effect = [("[]", "", plan_rc, 1), (output, message, rows_rc, 1)]
                result = run_mode(args, Path("psql"), Path("/tmp"), "db", "SELECT 1",
                                  Path(temporary), "cbo", "replacement", [], None)
                self.assertEqual(result["rows_count"], expected)
                self.assertEqual(execute.call_count, 1 if plan_rc else 2)
                self.assertEqual((Path(temporary) / "cbo.rows.csv").read_text(), "" if plan_rc else output)
                self.assertEqual((Path(temporary) / "cbo.rows.stderr").read_text(), "" if plan_rc else message)
                if expected is None:
                    self.assertIsNone(result["rows_bag_hash"])

    def test_named_sql_parameters_are_values_and_keep_all_instances(self) -> None:
        sql = "SELECT :v, :v, :flag, :n"
        rendered = instantiate(sql, {"v": "x'; DROP TABLE t;--", "flag": True, "n": None})
        import sqlglot
        tree = sqlglot.parse_one(rendered, read="postgres")
        self.assertEqual(tree.expressions[0].this, "x'; DROP TABLE t;--")
        self.assertEqual(tree.expressions[0], tree.expressions[1])
        for query, values in ((sql, {"v": 1}), ("SELECT :v", {"v": 1, "extra": 2}),
                              ("SELECT :v", {"v": [1]}), ("SELECT :v", {"v": float("nan")}),
                              ("SELECT :v; SELECT 2", {"v": 1}), ("SELECT :v, $1", {"v": 1}),
                              ("SELECT * FROM :v", {"v": "t"})):
            with self.assertRaises(ValueError):
                instantiate(query, values)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "tpch").mkdir()
            (root / "tpch/schema.sql").write_text("CREATE TABLE t(x int);")
            (root / "template.sql").write_text("SELECT * FROM t WHERE x >= :v")
            spec = {"schema_version": 1, "workload": "tpch", "parameter_design": {"method": "test"},
                    "templates": [{"id": "t", "sql_file": "template.sql", "cases": [
                        {"id": "one", "parameters": {"v": 1}}, {"id": "two", "parameters": {"v": 1}}]}]}
            path = root / "cases.json"
            path.write_text(json.dumps(spec))
            manifest = write_parameter_workload(path, root, root / "generated")
            self.assertEqual(len(manifest["queries"]), 2)  # Never collapse similar/equal SQL instances.
            self.assertEqual(manifest["queries"][0]["query_crc32"], manifest["queries"][1]["query_crc32"])
            self.assertEqual((root / "generated/tpch/schema.sql").read_text(), (root / "tpch/schema.sql").read_text())
            with self.assertRaises(FileExistsError):
                write_parameter_workload(path, root, root / "generated")
            spec["templates"][0]["cases"][1]["parameters"] = {}
            path.write_text(json.dumps(spec))
            with self.assertRaises(ValueError):
                write_parameter_workload(path, root, root / "invalid")
            self.assertFalse((root / "invalid").exists())

    def test_parameter_report_keeps_siblings_and_missing_or_failed_instances(self) -> None:
        manifest = {"sampling_unit": "declared_parameter_instances", "parameter_design": {"method": "test"},
                    "queries": [{"query": f"tpch/{name}", "query_crc32": name, "template": "same",
                                 "case": name, "parameters": {"x": i}}
                                for i, name in enumerate(("one", "two", "failed", "missing"))]}
        rejected = {"rule_hash": "r", "status": "match_rejected", "direct_insertions": None, "memo_outcome": None}
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for i, query in enumerate(manifest["queries"][:3]):
                run = {"optimizer": "pg_orca", "plan_rc": 0, "rows_rc": 0,
                       "experiment_outcomes": [{"stats_targets": []}], "candidate_events": [],
                       "dsl_observability": {"memo": {"group_expressions": i + 10}}, "fake_count": i + 1}
                if query["case"] == "failed":
                    run.update(plan_rc=124, error="timeout", experiment_outcomes=[])
                comparison = {"query_crc32": query["query_crc32"], "modes": {"replacement": run},
                              "rule_profile": {"rule_hash": "r"},
                              "stats_experiments": [{"path": "/tmp/observe.yaml", "modes": {"replacement": run},
                                  "comparisons": {"replacement": {"rows_equal": True, "plan_comparison": "identical"}}}]}
                path = root / query["query"] / "comparison.json"
                path.parent.mkdir(parents=True)
                path.write_text(json.dumps(comparison))
            with patch("ml_orca.trace.profile_rule_candidates.candidate_evidence", side_effect=lambda r: {
                    "complete": r["plan_rc"] == 0, "exclusions": [] if r["plan_rc"] == 0 else ["plan_timeout"],
                    "attempts": r["fake_count"], "rows": [rejected] * r["fake_count"]}):
                rows = parameter_candidate_evidence(manifest, root)["runs"]
                contribution = {"delta": None, "target_states": [{"predicate_structure": "unknown"}],
                                "dependencies": {"arms": {"off": {"edges": None}, "cbo": {"edges": []}}}}
                with patch("ml_orca.trace.profile_rule_candidates.cbo_contribution", return_value=[contribution]) as contrast:
                    profiled = parameter_candidate_evidence(manifest, root, "r")
                    self.assertEqual(profiled["runs"][0]["contribution"], contribution)
                    dependency = profiled["runs"][0]["contribution"]["dependencies"]["arms"]["cbo"]
                    self.assertNotIn("edges", dependency)
                    self.assertEqual(dependency["edge_count"], 0)
                    self.assertIn("comparison.json", dependency["source"])
                    self.assertNotIn("contribution", profiled["runs"][3])
                    self.assertEqual(contrast.call_args.args[0]["points"][0]["factors"], [])
                    self.assertEqual(profiled["runs"][0]["target_states"][0]["predicate_structure"], "unknown")
                with self.assertRaisesRegex(ValueError, "target rule mismatch"):
                    parameter_candidate_evidence(manifest, root, "another")
            self.assertEqual([r["status"] for r in rows], ["ok", "ok", "plan_timeout", "missing"])
            self.assertEqual([r["attempts"] for r in rows], [1, 2, None, None])
            self.assertEqual([r["memo_expressions"] for r in rows], [10, 11, None, None])
            self.assertIsNone(rows[2]["state_coverage"])
            self.assertIsNone(rows[3]["rule_state_coverage"])
            self.assertEqual(rows[0]["rule_state_coverage"]["r"]["attempts"], 1)
            manifest["queries"].append(manifest["queries"][0])
            with self.assertRaisesRegex(ValueError, "duplicate"):
                parameter_candidate_evidence(manifest, root)

    def test_copy_multiset_diagnosis_preserves_null_empty_duplicates_and_newlines(self) -> None:
        def fingerprint(text):
            return copy_result_summary(text)["rows_bag_hash"]
        self.assertEqual(fingerprint('"a\nb",1\nc,2\n'), fingerprint('c,2\n"a\nb",1\n'))
        self.assertNotEqual(fingerprint('\n'), fingerprint('""\n'))  # NULL versus empty text.
        self.assertNotEqual(fingerprint('a\na\nb\n'), fingerprint('a\nb\nb\n'))
        self.assertNotEqual(fingerprint('"a\nb"\n'), fingerprint('a\nb\n'))
        self.assertNotEqual(fingerprint('a,b\n'), fingerprint('"a,b"\n'))
        self.assertEqual(copy_result_summary('"a\nb"\n')["rows_count"], 1)

    def test_frozen_input_reference_checks_identity_and_never_fills_cached_rows(self) -> None:
        import zlib
        fingerprint = "0123456789abcdef"
        event = {"kind": "stats_observation", "experiment": "discovery", "fingerprint": fingerprint,
                 "operator": "CLogicalGet", "native_rows": 42}
        run = {"plan_rc": 0, "rows_rc": 0, "rows_hash": "same", "optimizer": "pg_orca",
               "experiment_outcomes": [{"experiment": "discovery", "stats_targets": []}], "stats_events": [event]}
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            files = [root / name for name in ("query.sql", "schema.sql", "setup.sql")]
            for path, content in zip(files, ("SELECT 1", "schema", "setup")):
                path.write_text(content)
            query, schema, setup = files
            crc = lambda p: f"{zlib.crc32(p.read_bytes()):08x}"
            source = root / "reference/tpch/q1/comparison.json"
            source.parent.mkdir(parents=True)
            (root / "reference/summary.json").write_text(json.dumps({"fixture": {
                "workload": "tpch", "schema_crc32": crc(schema), "setup": {"crc32": crc(setup)}}}))
            comparison = {"workload": "tpch", "query_crc32": crc(query),
                          "stats_experiments": [{"modes": {"native": run}}]}
            source.write_text(json.dumps(comparison))
            reference = load_input_stats_reference(source, "tpch", query, schema, setup)
            self.assertEqual(reference["targets"][0]["rows"], 42)
            self.assertFalse(reference["optimizer_consumed"])
            for path in files:
                content = path.read_text()
                path.write_text("changed")
                with self.assertRaisesRegex(ValueError, "identity mismatch"):
                    load_input_stats_reference(source, "tpch", query, schema, setup)
                path.write_text(content)
            for field, value in (("plan_rc", 124), ("optimizer", "postgres"),
                                 ("stats_events", [event, {"kind": "stats_injection"}])):
                old = run[field]
                run[field] = value
                source.write_text(json.dumps(comparison))
                with self.assertRaisesRegex(ValueError, "observation-only"):
                    load_input_stats_reference(source, "tpch", query, schema, setup)
                run[field] = old
            run["stats_events"].append({**event, "native_rows": 43})
            source.write_text(json.dumps(comparison))
            ambiguous = load_input_stats_reference(source, "tpch", query, schema, setup)
            self.assertEqual(ambiguous["targets"][0]["status"], "ambiguous")
            node = {"operator": "CLogicalGet", "reference_key": fingerprint, "rows": None, "stats_source": "missing"}
            unknown = {**node, "reference_key": "different"}
            current = {"modes": {"replacement": {"rows_rc": 0, "rows_hash": "same",
                "rule_input_observations": [{"input_context": {"root": node,
                    "children": [{"node": unknown}]}}]}}, "stats_experiments": [], "rule_profile": None}
            with patch.object(Path, "read_bytes", side_effect=AssertionError("reference read after query")), \
                 patch.object(Path, "read_text", side_effect=AssertionError("reference read after query")):
                annotate_input_stats_reference(current, reference)
                self.assertEqual(node["external_reference"], {"status": "available", "rows": 42})
                self.assertEqual(unknown["external_reference"]["status"], "unmatched")
                self.assertIsNone(node["rows"])
                self.assertEqual(node["stats_source"], "missing")
                annotate_input_stats_reference(current, ambiguous)
                self.assertEqual(node["external_reference"], {"status": "ambiguous", "rows": None})
                current["modes"]["replacement"]["rows_hash"] = "different"
                annotate_input_stats_reference(current, reference)
                self.assertEqual(node["external_reference"]["status"], "result_not_verified")

    def test_placement_pairs_use_cbo_and_keep_missing_failed_or_duplicate_blocks(self) -> None:
        run = {"plan_rc": 0, "rows_rc": 0, "rows_hash": "same", "optimizer": "pg_orca",
               "dsl_observability": {"memo": {"group_expressions": 20}}}
        samples = [{"phase": "measurement", "block": block, "scenario": 0, "arm": arm,
                    "status": "ok", "stats_experiment": None, "diagnostic_plan_matches": True,
                    "diagnostic_rows_hash": "same", "planning_ms": planning, "execution_ms": execution}
                   for block in range(2) for arm, planning, execution in (("rbo", 8, 5), ("cbo", 10, 4))]
        comparison = {"rule_profile": {"rule_hash": "target", "scenarios": [{
            "stats_experiment": None, "arms": {"rbo": run, "cbo": run,
                                                "off": {"plan_rc": 124}}}],
            "timing": {"source": "untraced_explain_analyze", "design": "randomized_complete_blocks",
                       "repeats": 2, "samples": samples}}}
        evidence = placement_evidence(comparison)
        row = evidence["scenarios"][0]
        self.assertEqual(evidence["baseline"], "cbo")
        self.assertFalse(evidence["automatic_migration"])
        self.assertEqual(row["valid_pairs"], 2)  # An OFF timeout does not invalidate RBO-versus-CBO.
        self.assertEqual(row["pairs"][0]["delta"], {"planning_ms": -2, "execution_ms": 1, "total_ms": -1})
        for field, value in (("status", "plan_timeout"), ("diagnostic_plan_matches", False),
                             ("planning_ms", float("nan")), ("execution_ms", -1),
                             ("diagnostic_rows_hash", "different"), ("stats_experiment", "other")):
            saved = samples[0][field]
            samples[0][field] = value
            row = placement_evidence(comparison)["scenarios"][0]
            self.assertEqual(row["valid_pairs"], 1)
            self.assertIsNone(row["pairs"][0]["delta"])
            samples[0][field] = saved
        samples.append(samples[0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            placement_evidence(comparison)
        samples.pop()
        samples.pop()
        row = placement_evidence(comparison)["scenarios"][0]
        self.assertEqual(row["attempted_pairs"], 2)
        self.assertEqual(row["valid_pairs"], 1)
        self.assertIn("cbo:missing_sample", row["pairs"][1]["exclusions"])
        comparison["rule_profile"]["scenarios"][0]["arms"]["cbo"] = {**run, "rows_hash": "different"}
        self.assertEqual(placement_evidence(comparison)["scenarios"][0]["valid_pairs"], 0)

    def test_local_inputs_keep_missing_stats_and_filter_only_by_rule_identity(self) -> None:
        observation = {"rule_hash": "target", "status": "match_rejected",
                       "input_sampling": "first_rule_status", "input_context": {
                           "capture": "before_evaluation", "root": {"rows": None}}}
        run = {"plan_rc": 124, "rows_rc": 124, "error": "timeout",
               "rule_input_observations": [observation, {**observation, "rule_hash": "another"}]}
        comparison = {"rule_profile": {"rule_hash": "target", "scenarios": [
            {"stats_experiment": "config", "arms": {"cbo": run}}]}}
        records = local_input_records(comparison)
        self.assertEqual(len(records), 1)
        self.assertIsNone(records[0]["input_context"]["root"]["rows"])
        self.assertEqual(records[0]["run_status"], "plan_timeout")
        observation["input_context"]["capture"] = "after_evaluation"
        with self.assertRaisesRegex(ValueError, "before evaluation"):
            local_input_records(comparison)

    def test_rule_distribution_ignores_query_identity_and_separates_anchors_and_failures(self) -> None:
        rows = [{"query": "example", "rule_hash": "r", "split": "discovery", "arm": "cbo",
                 "status": "ok", "target_applied": 0, "result_empty": False, "delta_memo_expressions": 0}]
        rows += [{**rows[0], "query": "failed", "status": "plan_timeout", "target_applied": None,
                  "result_empty": None, "delta_memo_expressions": None},
                 {**rows[0], "query": "anchor", "split": "anchor", "target_applied": 1,
                  "delta_memo_expressions": 210}]
        profile = rule_distribution(rows)
        self.assertEqual(profile, rule_distribution([{**r, "query": f"renamed-{i}"} for i, r in enumerate(rows)]))
        group = next(g for g in profile["groups"] if g["split"] == "discovery" and g["arm"] == "cbo")
        self.assertEqual(group["attempts"], 2)
        self.assertEqual(group["comparable"], 1)
        self.assertEqual(group["applied_samples"], 0)
        self.assertEqual(group["memo_delta"]["count"], 1)
        self.assertEqual(group["memo_delta"]["max"], 0)
        self.assertFalse(profile["generalization_validated"])

    def test_query_cohort_groups_literals_and_keeps_holdout_families_separate(self) -> None:
        self.assertEqual(query_features("SELECT * FROM t WHERE x=1 -- one")[0],
                         query_features("SELECT * FROM t WHERE x=9")[0])
        self.assertNotEqual(query_features("SELECT * FROM t WHERE x=1")[0],
                            query_features("SELECT * FROM t WHERE y=1")[0])
        with self.assertRaises(ValueError):
            query_features("SELECT 1; SELECT 2")
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            queries = root / "tpch/sql"
            queries.mkdir(parents=True)
            (root / "tpch/manifest.json").write_text("{}")
            for index in range(10):
                (queries / f"q{index}.sql").write_text(f"SELECT * FROM t WHERE x{index // 2}={index}")
            (queries / "bad.sql").write_text("SELECT 1; SELECT 2")
            cohort = build_cohort(root, ["tpch"], 2, 7, ["tpch/q0"])
            self.assertEqual(cohort, build_cohort(root, ["tpch"], 2, 7, ["tpch/q0"]))
            rows = cohort["queries"]
            self.assertEqual(sum(r["selected"] for r in rows), 3)
            self.assertEqual(sum(r["status"] == "parse_error" for r in rows), 1)
            families = {}
            for row in rows:
                if row["status"] != "ok":
                    continue
                families.setdefault(row["family"], set()).add(row["split"])
                if row["split"] == "holdout":
                    self.assertFalse(row["selected"])
            self.assertTrue(all(len(splits) == 1 for splits in families.values()))
            self.assertTrue(any(splits == {"holdout"} for splits in families.values()))
            expanded = build_cohort(root, ["tpch"], 3, 7, ["tpch/q0"])
            batch = incremental_cohort(expanded, cohort)
            self.assertEqual(sum(q["selected"] for q in batch["queries"]), 1)
            self.assertTrue(all(q["split"] == "discovery" for q in batch["queries"] if q["selected"]))
            with self.assertRaisesRegex(ValueError, "cumulative"):
                incremental_cohort(expanded, batch)
            expanded["queries"][0]["query_crc32"] = "changed"
            with self.assertRaisesRegex(ValueError, "preserve"):
                incremental_cohort(expanded, cohort)

    def test_stratified_cohort_preserves_frame_and_family_probabilities(self) -> None:
        cohort = {"seed": 7, "queries": [
            {"query": f"tpch/{family}{member}", "family": family, "workload": "tpch",
             "split": "holdout" if family == "holdout" else "anchor" if family == "anchor" else "discovery",
             "selected": family in ("prior", "anchor") and member == 0,
             "features": {"select": 1, "group": int(family == "rare")}}
            for family in ("a", "b", "c", "rare", "prior", "holdout", "anchor") for member in range(2)]}
        batch = stratified_cohort(cohort, 1)
        self.assertEqual(batch, stratified_cohort(cohort, 1))
        self.assertEqual(batch["eligible_families"], 4)
        selected = [q for q in batch["queries"] if q["selected"]]
        self.assertEqual(len(selected), 2)
        self.assertTrue(all(q["family"] in ("a", "b", "c", "rare") for q in selected))
        weights = family_design_weights(batch)
        for q in selected:
            pi = 1 if q["family"] == "rare" else 1 / 3
            self.assertEqual(q["family_inclusion_probability"], pi)
            self.assertEqual(q["sql_inclusion_probability"], pi / 2)
            self.assertEqual(weights[q["query"]], 1 / pi)  # Family mean, not SQL-total weight.
        self.assertEqual(sum(weights.values()), 4)
        with self.assertRaisesRegex(ValueError, "unknown"):
            family_design_weights({**batch, "sampling_unit": "unknown"})
        census = stratified_cohort(cohort, 100)
        self.assertEqual(len(family_design_weights(census)), 4)
        with self.assertRaisesRegex(ValueError, "cumulative"):
            stratified_cohort(batch, 1)
        for bad in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                stratified_cohort(cohort, bad)
        for bad in (0, float("nan"), 0.8):
            damaged = json.loads(json.dumps(batch))
            next(q for q in damaged["queries"] if q["selected"])["family_inclusion_probability"] = bad
            with self.assertRaisesRegex(ValueError, "probability"):
                family_design_weights(damaged)
        damaged = json.loads(json.dumps(batch))
        damaged["eligible_families"] += 1
        with self.assertRaisesRegex(ValueError, "frame size"):
            family_design_weights(damaged)
        damaged = json.loads(json.dumps(batch))
        damaged["strata"][0]["sampled_families"] += 1
        with self.assertRaisesRegex(ValueError, "sample count"):
            family_design_weights(damaged)
        # Literal variants may not leak across strata or cause a second member
        # of an already observed family to re-enter the sampling frame.
        cohort["queries"][0]["features"]["window"] = 1
        with self.assertRaisesRegex(ValueError, "crosses"):
            stratified_cohort(cohort, 1)

    def test_candidate_cohort_equal_family_weights_and_failed_denominators(self) -> None:
        names = ["a", "b", "timeout", "missing", "partial", "anchor"]
        cohort = {"queries": [{"query": f"tpch/{name}", "family": name, "selected": True,
                               "split": "anchor" if name == "anchor" else "discovery", "query_crc32": name}
                              for name in names]}
        def row(ready, elapsed):
            return {"rule_hash": "r", "status": "ready_cbo" if ready else "match_rejected",
                    "input_context": {"root": {"operator": "CLogicalSelect"},
                                      "source_shape": {"complete": True, "pattern_nodes": 0, "nodes": 17}},
                    "shape_features": {"source_subqueries": "no_subquery"}, "match_us": elapsed,
                    "constraint_us": 0, "instantiate_us": 0, "direct_insertions": 4 if ready else None,
                    "memo_outcome": {"status": "memo_inserted"} if ready else None}
        baseline = {"plan_rc": 0, "rows_rc": 0, "optimizer": "pg_orca"}
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in names:
                if name == "missing":
                    continue
                run = {**baseline, "rows_count": 2, "experiment_outcomes": [{"stats_targets": []}], "candidate_events": [],
                       "fake_rows": [row(True, 10)] if name != "b" else [row(False, 1)] * 9,
                       "partial": name == "partial"}
                if name == "timeout":
                    run["plan_rc"] = 124
                point = {"path": "same", "modes": {"replacement": run},
                         "comparisons": {"replacement": {"rows_equal": True, "plan_comparison": "identical"}}}
                path = root / f"tpch/{name}/comparison.json"
                path.parent.mkdir(parents=True)
                path.write_text(json.dumps({"query_crc32": name, "stats_experiments": [point],
                                            "rows_equal": False, "rows_bag_equal": True,
                                            "forbidden_native_origins": ["native_origin"],
                                            "modes": {"replacement": baseline}}))
            with patch("ml_orca.trace.profile_rule_candidates.candidate_evidence", side_effect=lambda r: {
                "complete": not r["partial"], "exclusions": ["incomplete"] if r["partial"] else [],
                "rows": r["fake_rows"], "attempts": len(r["fake_rows"])}):
                report = cohort_candidate_evidence(cohort, root)
                self.assertEqual(report["selected_families"], 6)
                self.assertEqual(report["complete_families"], 3)
                self.assertFalse(report["runs"][0]["native_rows_equal"])
                self.assertTrue(report["runs"][0]["native_rows_bag_equal"])
                self.assertEqual(report["runs"][0]["forbidden_native_origins"], ["native_origin"])
                self.assertEqual(report["runs"][0]["result_rows"], 2)
                self.assertEqual([r["status"] for r in report["runs"]],
                                 ["ok", "ok", "plan_timeout", "missing", "incomplete_trace", "ok"])
                group = next(g for g in report["groups"] if g["split"] == "discovery")
                self.assertEqual(group["families"], 2)
                self.assertEqual(group["attempts"], 10)
                self.assertEqual(group["mean_family_ready_rate"], 0.5)  # Not pooled 1/10.
                self.assertEqual(group["mean_family_evaluation_us"], 5.5)
                self.assertEqual(group["source_nodes_band"], 16)
                self.assertTrue(all(r["attempts"] is None for r in report["runs"] if r["status"] != "ok"))
                weighted = {"sampling_unit": "stratified_discovery_family_then_uniform_member",
                            "eligible_families": 7, "strata": [], "queries": []}
                for q in cohort["queries"]:
                    if q["split"] == "anchor":
                        continue
                    size = 3 if q["family"] == "a" else 1
                    weighted["queries"].append({**q, "stratum": q["family"], "family_inclusion_probability": 1 / size})
                    weighted["strata"].append({"stratum": q["family"], "families": size, "sampled_families": 1})
                report = cohort_candidate_evidence(weighted, root)
                group = report["groups"][0]
                self.assertEqual(group["mean_family_ready_rate"], 0.75)
                self.assertEqual(group["mean_family_evaluation_us"], 7.75)
                self.assertEqual(group["mean_family_status_rates"], {"ready_cbo": 0.75, "match_rejected": 0.25})
                self.assertEqual(group["mean_family_direct_insertions_per_attempt"], 3)
                self.assertEqual(group["mean_family_root_inserted_per_attempt"], 0.75)
                self.assertEqual(report["weighted_status_share"]["ok"], 4 / 7)
                self.assertEqual(report["weighted_status_share"]["plan_timeout"], 1 / 7)
            cohort["queries"][0]["split"] = "holdout"
            with self.assertRaisesRegex(ValueError, "holdout"):
                cohort_candidate_evidence(cohort, root)

    def test_cohort_report_separates_nonapplication_from_failure_and_identity_mismatch(self) -> None:
        cohort = {"queries": [{"query": "tpch/q1", "family": "f", "split": "discovery",
                               "selected": True, "query_crc32": "abcd"}]}
        run = {"plan_rc": 0, "rows_rc": 0, "rows_hash": "same", "optimizer": "pg_orca",
               "dsl_observability": {"memo": {"group_expressions": 10}}, "profile_rule_statuses": []}
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            self.assertTrue(all(r["status"] == "missing" for r in cohort_results(cohort, root)))
            path = root / "tpch/q1/comparison.json"
            path.parent.mkdir(parents=True)
            result = {"query_crc32": "abcd", "rule_profile": {"rule_hash": "r", "scenarios": [{
                "stats_experiment": None, "arms": {"off": run, "rbo": run,
                    "cbo": {**run, "plan_rc": 124, "error": "timeout"}}}]}}
            path.write_text(json.dumps(result))
            rows = cohort_results(cohort, root)
            self.assertEqual(rows[1]["target_applied"], 0)
            self.assertEqual(rows[1]["delta_memo_expressions"], 0)
            self.assertEqual(rows[2]["status"], "plan_timeout")
            self.assertIsNone(rows[2]["target_applied"])
            result["query_crc32"] = "changed"
            path.write_text(json.dumps(result))
            self.assertTrue(all(r["status"] == "query_identity_mismatch" for r in cohort_results(cohort, root)))

    def test_timing_randomized_blocks_and_plan_measurement_filter(self) -> None:
        schedule = list(timing_schedule(2, 3, 1, 7))
        self.assertEqual(schedule, list(timing_schedule(2, 3, 1, 7)))
        self.assertNotEqual(schedule, list(timing_schedule(2, 3, 1, 8)))
        self.assertEqual(len(schedule), 24)
        binary_schedule = list(timing_schedule(2, 3, 1, 7, ("off", "cbo")))
        self.assertEqual(len(binary_schedule), 16)
        custom = list(timing_schedule(2, 3, 1, 7, ('baseline', 'bounded', 'disabled')))
        self.assertEqual(len(custom), 24)
        for phase, block in {(p, b) for p, b, _, _ in custom}:
            self.assertEqual({(i, a) for p, b, i, a in custom if (p, b) == (phase, block)},
                             {(i, a) for i in range(2) for a in ('baseline', 'bounded', 'disabled')})
        self.assertEqual({arm for _, _, _, arm in binary_schedule}, {"off", "cbo"})
        for block in range(3):
            self.assertEqual({(i, arm) for phase, b, i, arm in binary_schedule if phase == "measurement" and b == block},
                             {(i, arm) for i in range(2) for arm in ("off", "cbo")})
        with self.assertRaises(ValueError):
            list(timing_schedule(1, 1, 0, 7, ("cbo",)))
        for phase, rounds in (("warmup", 1), ("measurement", 3)):
            for block in range(rounds):
                self.assertEqual({(i, arm) for p, b, i, arm in schedule if (p, b) == (phase, block)},
                                 {(i, arm) for i in range(2) for arm in ("off", "rbo", "cbo")})
        plan = {"Node Type": "Sort", "Sort Key": ["x"], "Actual Rows": 4, "Shared Hit Blocks": 5,
                "Plans": [{"Node Type": "Seq Scan", "Filter": "x > 0", "Actual Loops": 1}]}
        self.assertEqual(timing_plan(plan), {"Node Type": "Sort", "Sort Key": ["x"],
                         "Plans": [{"Node Type": "Seq Scan", "Filter": "x > 0"}]})

    def test_untraced_timing_preserves_failures_and_separate_validation(self) -> None:
        args = SimpleNamespace(timing_repeats=2, timing_warmups=1, timing_seed=7,
                               profile_policies={arm: None for arm in ("off", "rbo", "cbo")},
                               port=1, timeout=60)
        plan = {"Node Type": "Result", "Actual Rows": 1}
        diagnostic = {"plan": plan, "plan_rc": 0, "rows_rc": 0, "rows_hash": "same",
                      "optimizer": "pg_orca"}
        scenarios = [{"stats_experiment": None,
                      "arms": {arm: diagnostic for arm in ("off", "rbo", "cbo")}}]
        stdout = json.dumps([{"Plan": plan, "Optimizer": "pg_orca", "Planning Time": 2,
                              "Execution Time": 3}])
        with tempfile.TemporaryDirectory() as temporary, patch("ml_orca.collect.run_workload_comparison.psql") as execute:
            execute.side_effect = [("", "TIMEOUT", 124, 60000), *[(stdout, "", 0, 8)] * 8]
            result = run_profile_timing(args, Path("psql"), Path("/tmp"), "db", "SELECT 1",
                                        Path(temporary), [], scenarios)
            self.assertEqual(len(result["samples"]), 9)
            self.assertEqual(result["samples"][0]["status"], "plan_timeout")
            self.assertIsNone(result["samples"][0]["execution_ms"])
            self.assertEqual(result["samples"][1]["comparison_exclusions"], [])
            self.assertNotIn("rows_rc", result["samples"][1])
            self.assertEqual(len((Path(temporary) / "timing-samples.jsonl").read_text().splitlines()), 9)
            for call in execute.call_args_list:
                self.assertFalse(call.kwargs["retry_on_server_failure"])
                self.assertIn("SET pg_orca.trace_dsl_rule=off", call.args[4])
                self.assertIn("SET optimizer_print_optimization_stats=off", call.args[4])
            execute.reset_mock()
            execute.side_effect = [(stdout, "", 0, 8)] * 6
            args.profile_policies = {arm: None for arm in ("off", "cbo")}
            scenarios[0]["arms"].pop("rbo")
            result = run_profile_timing(args, Path("psql"), Path("/tmp"), "db", "SELECT 1", Path(temporary), [], scenarios)
            self.assertEqual(result["arms"], ["off", "cbo"])
            self.assertEqual(len(result["samples"]), 6)
            self.assertEqual({s["arm"] for s in result["samples"]}, {"off", "cbo"})
            execute.reset_mock()
            execute.side_effect = [(stdout, "", 0, 8)] * 6
            args.profile_policies = {arm: None for arm in ('default', 'bounded')}
            scenarios[0]['arms'] = {arm: diagnostic for arm in args.profile_policies}
            result = run_profile_timing(args, Path('psql'), Path('/tmp'), 'db', 'SELECT 1', Path(temporary), [], scenarios)
            self.assertEqual(result['arms'], ['default', 'bounded'])
            self.assertTrue(all(not s['comparison_exclusions'] for s in result['samples']))

    def test_observed_edges_preserve_missing_empty_and_raw_evidence(self) -> None:
        self.assertIsNone(observed_rule_edges({}, None))
        self.assertEqual(observed_rule_edges({"rule_edges": []}, None), [])
        edge = {"kind": "rule_edge", "src_rule": "r", "dst_rule": "s", "target_path": "r/1"}
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "old.trace"
            path.write_text('DSL_TRACE {"kind":"application"}\nDSL_TRACE ' + json.dumps(edge) + '\n')
            self.assertEqual(observed_rule_edges({}, path), [edge])
            self.assertEqual(observed_rule_edges({"rule_edges": []}, path), [])

    def test_search_contribution_requires_both_complete_comparable_arms(self) -> None:
        arms = {"off": {"n": 2}, "cbo": {"n": 5}}
        lifecycle = {"complete": True, "exclusions": [], "status_counts": {"best_updated": 1},
                     "materialized_candidates": 1, "ever_best_candidates": 1, "selected_distinct_candidates": 1}
        checks = {"complete": True, "exclusions": [], "status_counts": {"prune": {"pruned": 3}}}
        with patch("ml_orca.trace.profile_rule_candidates.cost_evidence", side_effect=lambda run: {
                "complete": True, "exclusions": [], "status_counts": {"costed": run["n"]}}), \
             patch("ml_orca.trace.profile_rule_candidates.cost_lifecycle_evidence", return_value=lifecycle), \
             patch("ml_orca.trace.profile_rule_candidates.search_check_evidence", return_value=checks):
            report = search_contribution(arms, [])
            self.assertTrue(report["complete"])
            self.assertEqual(report["delta"]["cost:costed"], 3)
            self.assertEqual(report["delta"]["prune:pruned"], 0)
            self.assertEqual(report["arms"]["off"]["metrics"]["cost:costed"], 2)
            self.assertIsNone(search_contribution(arms, ["rows_differ"])["delta"])
            checks.update(complete=False, exclusions=["search_check_count_mismatch"])
            report = search_contribution(arms, [])
            self.assertFalse(report["complete"])
            self.assertIsNone(report["delta"])
            self.assertIsNone(report["arms"]["cbo"]["metrics"])
            self.assertIn("off:search_check_count_mismatch", report["exclusions"])
        old = search_contribution({"off": {}, "cbo": {}}, [])
        self.assertIsNone(old["delta"])  # An absent trace is not zero work.

    def test_target_cost_lineage_requires_exact_new_root_origin(self) -> None:
        target = [{"memo_outcome": {"status": "memo_inserted", "group": 3, "group_expression": 1}},
                  {"memo_outcome": {"status": "memo_deduplicated", "group": 3, "group_expression": 2}}]
        run = {"cost_events": [
            {"sequence": 1, "origin_group": 3, "origin_expression": 1, "status": "costed", "cost": 12,
             "context_best_cost_at_event": 10, "operator": "CPhysicalHashAgg", "required_columns": 2,
             "required_order_columns": 1},
            {"sequence": 2, "origin_group": 3, "origin_expression": 2, "status": "costed"},
            {"sequence": 3, "origin_group": 4, "origin_expression": 1, "status": "costed"}],
            "cost_lifecycle_events": [{"candidate_sequence": 1, "status": "retained_new"},
                                      {"candidate_sequence": 2, "status": "selected_plan"}]}
        result = target_root_costs(run, target)
        self.assertEqual(result["cost_sequences"], [1])
        self.assertEqual(result["comparisons"][0]["cost_gap"], 2)
        self.assertEqual(result["comparisons"][0]["operator"], "CPhysicalHashAgg")
        self.assertEqual(result["comparisons"][0]["required_order_columns"], 1)
        run["cost_events"][0]["context_best_cost_at_event"] = 0
        self.assertEqual(target_root_costs(run, target)["comparisons"][0]["cost_gap"], 12)
        run["cost_events"][0].pop("context_best_cost_at_event")
        self.assertIsNone(target_root_costs(run, target)["comparisons"][0]["cost_gap"])
        self.assertEqual(result["lifecycle_status_counts"], {"retained_new": 1})
        self.assertEqual(target_root_costs(run, [])["cost_sequences"], [])

    def test_cost_origin_chain_crosses_lowering_without_group_cooccurrence(self) -> None:
        event = {'experiment': 'e', 'sequence': 1, 'group': 3, 'group_expression': 9,
                 'optimization_context': 0, 'optimization_request': 0, 'search_stage': 0,
                 'memo_version': 10, 'preceding_rule_candidates': 1, 'status': 'costed',
                 'cost_kind': 'computed', 'cost': 12, 'context_best_cost_at_event': 10,
                 'origin_group': 3, 'origin_expression': 2,
                 'origin_chain': [{'group': 3, 'group_expression': 2}, {'group': 3, 'group_expression': 1}]}
        run = {'plan_rc': 0, 'rows_rc': 0, 'optimizer': 'pg_orca', 'cost_events': [event],
               'cost_lifecycle_events': [], 'experiment_outcomes': [{'experiment': 'e', 'stats_targets': [],
               'cost_trace_version': 1, 'cost_candidates': 1, 'rule_candidates': 1}]}
        target = [{'memo_outcome': {'status': 'memo_inserted', 'group': 3, 'group_expression': 1}}]
        self.assertTrue(cost_evidence(run)['complete'])
        self.assertEqual(target_root_costs(run, target)['cost_sequences'], [])
        self.assertEqual(target_root_costs(run, target, True)['cost_sequences'], [1])
        target.append({'memo_outcome': {'status': 'memo_inserted', 'group': 3, 'group_expression': 2}})
        self.assertEqual(target_root_costs(run, target, True)['cost_sequences'], [1])  # Not double credit.
        target[0]['memo_outcome']['group'] = 4
        self.assertEqual(target_root_costs(run, target[:1], True)['cost_sequences'], [])
        chain = event['origin_chain']
        for invalid, reason in [(None, 'invalid_origin_chain'), (chain[::-1], 'origin_chain_head_mismatch'),
                                (chain + chain[:1], 'cyclic_origin_chain'), ([], 'origin_chain_head_mismatch')]:
            event['origin_chain'] = invalid
            self.assertIn(reason, cost_evidence(run)['exclusions'])
        del event['origin_chain']
        self.assertTrue(cost_evidence(run)['complete'])  # Old direct-only logs remain usable.
        with self.assertRaisesRegex(ValueError, 'missing_origin_chain'):
            target_root_costs(run, target, True)

    def test_generated_cost_observations_follow_inserted_candidate_provenance(self) -> None:
        target = [{"sequence": 7, "memo_outcome": {"status": "memo_inserted"},
                   "pre_evaluation_state": {"provenance": {"root_memo": {"group": 3},
                       "child_memo": [{"position": 0, "group": 2}]}}}]
        run = {"stats_events": [{"site": "memo_group", "group": 3,
                                  "operator": "CLogicalGbAgg", "native_rows": 4},
                                 {"site": "memo_group", "group": 2,
                                  "operator": "CLogicalUnionAll", "native_rows": 100}],
               "cost_events": [
                   {"sequence": 10, "status": "costed", "operator": "CPhysicalScan", "rows": 100},
                   {"sequence": 11, "status": "costed", "operator": "CPhysicalHashAgg", "rows": 4,
                    "cost": 3, "child_contexts": [{"cost_candidate_sequence": 10}],
                    "dsl_origin_instances": [{"candidate_sequence": 7, "relation": "memo_consumes",
                                               "target_path": "r/0/0"}]},
                   {"sequence": 12, "status": "costed", "operator": "CPhysicalHashAgg", "rows": 9,
                    "dsl_origin_instances": [{"candidate_sequence": 8, "relation": "memo_consumes",
                                               "target_path": "r/0/1"}]}]}
        result = target_generated_costs(run, target)
        self.assertEqual(result["source_roots"][0]["rows"], 4)
        self.assertEqual(result["source_children"][0]["rows"], 100)
        self.assertEqual(result["physical_observations"], [{"sequence": 11,
            "target_paths": ["r/0/0"], "operator": "CPhysicalHashAgg", "rows": 4, "cost": 3,
            "children": [{"sequence": 10, "operator": "CPhysicalScan", "rows": 100}]}])
        report = validate_local_cost_model([{"runs": [{"case": "x", "parameters": {}, "status": "ok",
            "native_rows_equal": True, "contribution": {"delta": {"optimizer_cost": -0.43,
            "memo_expressions": 1}, "pairs": [], "target_generated_costs": result}}]}],
            "CLogicalUnionAll", "CPhysicalHashAgg", "r/0/0", -.005, .0175)
        self.assertAlmostEqual(report["rows"][0]["predicted_cost_delta"], -.43)
        self.assertAlmostEqual(report["mean_absolute_error"], 0)

    def test_post_search_attribution_is_nonexclusive_and_not_pre_features(self) -> None:
        rows = [{'rule_hash': rule, 'memo_outcome': {'status': 'memo_inserted',
                 'group': 3, 'group_expression': expr}} for rule, expr in [('a', 1), ('b', 2)]]
        run = {'cost_events': [{'sequence': 1, 'origin_group': 3, 'origin_expression': 2,
                 'status': 'costed', 'origin_chain': [{'group': 3, 'group_expression': 2},
                                                     {'group': 3, 'group_expression': 1}]}],
               'cost_lifecycle_events': []}
        with patch('ml_orca.trace.profile_rule_candidates.candidate_evidence', return_value={'rows': rows, 'exclusions': []}), \
             patch('ml_orca.trace.profile_rule_candidates.cost_lifecycle_evidence', return_value={'exclusions': []}):
            report = post_search_evidence(run)
            self.assertTrue(report['complete'])
            self.assertFalse(report['usable_as_pre_evaluation_features'])
            self.assertEqual(report['rules']['a']['direct']['cost_sequences'], [])
            self.assertEqual(report['rules']['a']['recorded_descendants']['cost_sequences'], [1])
            self.assertEqual(report['rules']['b']['recorded_descendants']['cost_sequences'], [1])
            self.assertEqual(report['attributed_distinct_cost_events'], 1)  # Not 1 + 1.
            rows[0]['memo_outcome']['status'] = 'memo_duplicate'
            self.assertNotIn('a', post_search_evidence(run)['rules'])
            del run['cost_events'][0]['origin_chain']
            invalid = post_search_evidence(run)
            self.assertFalse(invalid['complete'])
            self.assertIsNone(invalid['rules'])
            self.assertIsNone(invalid['attributed_distinct_cost_events'])
        self.assertIsNone(post_search_evidence({})['rules'])

    def test_cbo_contribution_separates_fallback_from_performance(self) -> None:
        run = {"optimizer": "pg_orca", "plan_rc": 0, "rows_rc": 0, "rows_hash": "same",
               "experiment_outcomes": [{"stats_targets": []}]}
        off, cbo = dict(run), dict(run)
        comparison = {"rule_profile": {"rule_hash": "r", "arms": ["off", "cbo"],
                       "policy_snapshots": {"off": "off", "cbo": "cbo"}, "scenarios": [
                           {"stats_experiment": "/tmp/card.yaml", "arms": {"off": off, "cbo": cbo},
                            "comparisons": {"cbo": {"plan_comparison": "identical"}}}]}}
        comparison.update(join_enumeration_replaced=False,
                          forbidden_native_origins=["CXformInnerJoinCommutativity"])
        off["native_memo_origins"] = cbo["native_memo_origins"] = ["CXformInnerJoinCommutativity"]
        diagnostics = {"off": [{"status": "ok", "memo_expressions": 10, "optimizer_cost": 5}],
                       "cbo": [{"status": "ok", "memo_expressions": 14, "optimizer_cost": 3}]}
        manifest = {"points": [{"file": "card.yaml", "factors": [1]}]}
        target = {"rule_hash": "r", "status": "ready_cbo", "direct_insertions": 3,
                  "memo_outcome": {"status": "memo_inserted"}}
        other = {"rule_hash": "other", "status": "constraint_rejected", "failed_constraint": "Unique",
                 "direct_insertions": None, "memo_outcome": None}
        cbo_rows, off_rows = [target, other], [other]
        samples = [{"file": "card.yaml", "arm": "cbo", "exclusions": [], "planning_ms": 2,
                    "execution_ms": 3, "delta_planning_ms": 1, "delta_execution_ms": -1}]
        comparison["rule_profile"]["timing"] = {}  # Parsed timing is mocked below.
        with patch("ml_orca.trace.profile_rule_candidates.profile_points", return_value=diagnostics), \
             patch("ml_orca.trace.profile_rule_candidates.timing_points", return_value=samples), \
             patch("ml_orca.trace.profile_rule_candidates.candidate_evidence", side_effect=lambda r: {
                 "complete": True, "exclusions": [], "attempts": len(cbo_rows if r is cbo else off_rows),
                 "rows": cbo_rows if r is cbo else off_rows}):
            row = cbo_contribution(manifest, comparison, Path("/tmp"))[0]
            self.assertEqual(row["delta"], {"attempts": 1, "memo_expressions": 4, "optimizer_cost": -2})
            self.assertEqual(row["target_root_inserted"], 1)
            self.assertFalse(row["replacement_audit"]["join_enumeration_replaced"])
            self.assertEqual(row["native_origins"]["cbo"], ["CXformInnerJoinCommutativity"])
            self.assertEqual(row["rule_deltas"]["r"]["direct_insertions"], 3)
            self.assertEqual(row["rule_deltas"]["other"]["constraint:Unique"], 0)
            self.assertEqual(row["other_rule_attempts_delta"], 0)
            self.assertEqual(row["pairs"][0]["delta_execution_ms"], -1)
            comparison["artifact_provenance"] = {"endpoints_equal": False}
            changed = cbo_contribution(manifest, comparison, Path("/tmp"))[0]
            self.assertIn("experiment_artifacts_changed", changed["exclusions"])
            self.assertIsNone(changed["delta"])
            self.assertIsNone(changed["pairs"][0]["delta_execution_ms"])
            del comparison["artifact_provenance"]
            del comparison["rule_profile"]["timing"]
            untimed = cbo_contribution(manifest, comparison, Path("/tmp"))[0]
            self.assertEqual(untimed["pairs"], [])
            self.assertEqual(untimed["delta"], row["delta"])
            comparison["rule_profile"]["timing"] = {}
            cbo_rows.append(other)
            row = cbo_contribution(manifest, comparison, Path("/tmp"))[0]
            self.assertEqual(row["other_rule_attempts_delta"], 1)
            self.assertEqual(row["rule_deltas"]["other"]["constraint:Unique"], 1)
            cbo_rows.pop()
            off_rows.extend([other, other])
            row = cbo_contribution(manifest, comparison, Path("/tmp"))[0]
            self.assertEqual(row["other_rule_attempts_delta"], -2)
            self.assertEqual(row["rule_deltas"]["other"]["attempts"], -2)
            off_rows[:] = [other]
            off["optimizer"] = "postgres"
            diagnostics["off"][0]["status"] = "fallback"
            row = cbo_contribution(manifest, comparison, Path("/tmp"))[0]
            self.assertTrue(row["off_fallback_cbo_ok"])
            self.assertIsNone(row["delta"])
            self.assertIsNone(row["rule_deltas"])
            self.assertIsNone(row["other_rule_attempts_delta"])
            self.assertIsNone(row["pairs"][0]["delta_execution_ms"])
            self.assertEqual(row["target_ready"], 1)  # Preserve CBO evidence even when OFF is unusable.
        comparison["rule_profile"]["arms"].insert(1, "rbo")
        with self.assertRaisesRegex(ValueError, "OFF/CBO"):
            cbo_contribution(manifest, comparison, Path("/tmp"))

    @patch("ml_orca.collect.run_workload_comparison.wait_ready")
    @patch("ml_orca.collect.run_workload_comparison.run")
    def test_timing_psql_never_retries(self, run, ready) -> None:
        run.return_value = subprocess.CompletedProcess([], 2, "", "database system is in recovery mode")
        result = psql(Path("psql"), Path("/tmp"), 1, "db", "SELECT 1", 1,
                      retry_on_server_failure=False)
        self.assertEqual(result[2], 2)
        self.assertEqual(run.call_count, 1)
        ready.assert_not_called()

    @patch("ml_orca.experiments.plot_stats_sweep.profile_points", return_value={
        arm: [{"status": "ok"}] for arm in ("off", "rbo", "cbo")})
    def test_timing_plot_retains_failed_pairs_and_rejects_missing_samples(self, diagnostics) -> None:
        path = str(Path("/tmp/test-card.yaml"))
        manifest = {"points": [{"file": "test-card.yaml", "factors": [1]}]}
        samples = [{"phase": phase, "block": block, "scenario": index, "arm": arm,
                    "sequence": seq, "planning_ms": 3, "execution_ms": 4,
                    "comparison_exclusions": ["plan_timeout"] if arm == "off" and block == 0 else []}
                   for seq, (phase, block, index, arm) in enumerate(timing_schedule(1, 2, 0, 7))]
        comparison = {"rule_profile": {"scenarios": [{"stats_experiment": path}],
                      "timing": {"repeats": 2, "warmups": 0, "seed": 7, "samples": samples}}}
        points = timing_points(manifest, comparison, Path("/tmp"))
        self.assertEqual(len(points), 6)
        for point in points:
            if point["block"] == 0:
                self.assertIsNone(point["delta_execution_ms"])
                self.assertIn("off_not_comparable", point["exclusions"])
            else:
                self.assertEqual(point["delta_execution_ms"], 0)
        diagnostics.return_value["cbo"][0]["status"] = "manifest_target_mismatch"
        for point in timing_points(manifest, comparison, Path("/tmp")):
            if point["arm"] == "cbo":
                self.assertIsNone(point["execution_ms"])
                self.assertIn("cbo:manifest_target_mismatch", point["exclusions"])
        samples.pop()
        with self.assertRaisesRegex(ValueError, "complete randomized schedule"):
            timing_points(manifest, comparison, Path("/tmp"))

    def test_lero_geometric_grid_covers_declared_ratio_interval(self) -> None:
        self.assertEqual(geometric_factors(2, 4), [0.25, 0.5, 1, 2, 4])
        self.assertEqual(geometric_factors(2, 1), [1])
        for alpha, delta in ((2, 100), (3, 8), (1.5, 10)):
            grid = geometric_factors(alpha, delta)
            for i in range(101):
                ratio = math.exp(-math.log(delta) + 2 * math.log(delta) * i / 100)
                self.assertLessEqual(min(max(f / ratio, ratio / f) for f in grid), alpha)
        for alpha, delta in ((1, 4), (2, 0), (float("inf"), 4), (2, float("nan"))):
            with self.assertRaises(ValueError):
                geometric_factors(alpha, delta)

    def test_cardinality_probes_use_count_and_retain_failures(self) -> None:
        probes = [{"fingerprint": "0123456789abcdef", "operator": "CLogicalGet", "sql": "SELECT * FROM t;"}]
        with patch("ml_orca.collect.run_workload_comparison.psql", return_value=("17\n", "", 0, 2.0)) as execute:
            result = collect_cardinalities(Path("psql"), Path("/tmp"), 1, "db", probes, 60)
            self.assertEqual(result[0]["actual_rows"], 17)
            sql = execute.call_args.args[4]
            self.assertIn("READ ONLY", sql)
            self.assertIn("SELECT COUNT(*) FROM (SELECT * FROM t)", sql)
        for stdout, rc in (("", 124), ("1\n2\n", 0), ("-1", 0)):
            with patch("ml_orca.collect.run_workload_comparison.psql", return_value=(stdout, "failure", rc, 2.0)):
                result = collect_cardinalities(Path("psql"), Path("/tmp"), 1, "db", probes, 60)
                self.assertEqual(result[0]["status"], "error")
                self.assertIsNone(result[0]["actual_rows"])
        with self.assertRaises(ValueError):
            collect_cardinalities(Path("psql"), Path("/tmp"), 1, "db", probes * 2, 60)

    def test_catalog_context_is_read_only_and_preserves_missing_statistics(self) -> None:
        catalog = {'captured_at': '2026-09-12T00:00:00Z', 'settings': {},
                   'relations': [{'oid': 1, 'estimated_rows': None}, {'oid': 2, 'estimated_rows': 0}],
                   'columns': [], 'statistics': [{'n_distinct': -0.5}], 'constraints': [], 'indexes': []}
        with patch('ml_orca.collect.run_workload_comparison.psql', return_value=(json.dumps(catalog), '', 0, 3.0)) as execute:
            result = collect_catalog_context(Path('psql'), Path('/tmp'), 1, 'db', 60)
            self.assertEqual(result['status'], 'ok')
            self.assertEqual(result['catalog'], catalog)
            self.assertEqual(result['elapsed_ms'], 3.0)
            sql = execute.call_args.args[4]
            self.assertIn('REPEATABLE READ READ ONLY', sql)
            self.assertIn('pg_orca.enable_orca=off', sql)
            self.assertNotIn('ANALYZE', sql)
            self.assertFalse(execute.call_args.kwargs['retry_on_server_failure'])
        for stdout, rc in (('', 124), ('null', 0), ('{}', 0), ('[]', 0), ('invalid', 0)):
            with patch('ml_orca.collect.run_workload_comparison.psql', return_value=(stdout, 'failed', rc, 1.0)):
                result = collect_catalog_context(Path('psql'), Path('/tmp'), 1, 'db', 60)
                self.assertEqual(result['status'], 'error')
                self.assertIsNone(result['catalog'])
                self.assertEqual(result['returncode'], rc)

    def test_feature_graph_freezes_all_evidence_before_collection(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            output = root / 'collection'
            output.mkdir()
            source = root / 'graph.json'
            graph = {'schema_version': 2, 'nodes': [{'rule_hash': 'a'*16}],
                     'edges': [{'src_rule': 'a'*16, 'dst_rule': 'a'*16, 'target_path': p}
                               for p in ('r', 'r/0')],
                     'learning_metadata': {'feature_cutoff': None}, 'unresolved_inputs': ['placeholder']}
            raw = json.dumps(graph).encode()
            source.write_bytes(raw)
            receipt = freeze_feature_graph(source, output)
            self.assertEqual((output / 'feature-graph.json').read_bytes(), raw)
            self.assertEqual((receipt['nodes'], receipt['edges']), (1, 2))
            self.assertEqual(receipt['capture'], 'before_server_start')
            self.assertFalse(receipt['historical_split_verified'])
            self.assertEqual(json.loads((output / 'feature-graph-snapshot.json').read_text()), receipt)
            self.assertEqual(artifact_snapshot({'graph': output / 'feature-graph.json'})['graph'], receipt['snapshot'])
            source.write_text('{}')
            self.assertEqual((output / 'feature-graph.json').read_bytes(), raw)
            with self.assertRaises(ValueError):
                freeze_feature_graph(output / 'feature-graph.json', output)
            source.write_bytes(raw)
            with self.assertRaises(FileExistsError):
                freeze_feature_graph(source, output)
            native_raw = json.dumps({**graph, 'schema_version': 1}).encode()
            source.write_bytes(native_raw)
            native_output = root / 'native_collection'
            native_output.mkdir()
            native_receipt = freeze_feature_graph(source, native_output)
            self.assertEqual((native_output / 'feature-graph.json').read_bytes(), native_raw)
            self.assertEqual(native_receipt['edges'], 2)
            bad_graphs = [{}, {'schema_version': 2, 'nodes': [], 'edges': graph['edges']},
                          *[{**graph, 'schema_version': version} for version in (True, 0, 3, None)],
                          {**graph, 'nodes': graph['nodes'] * 2},
                          {**graph, 'nodes': [None]}, {**graph, 'edges': [None]},
                          {**graph, 'edges': [{'src_rule': [], 'dst_rule': 'a'*16}]},
                          {**graph, 'unknown': float('nan')}]
            for bad in bad_graphs:
                source.write_text(json.dumps(bad))
                with self.assertRaises(ValueError):
                    freeze_feature_graph(source, output)
            argv = ['runner', '--pg-config', 'pg_config', '--audit-bin', 'audit', '--feature-graph', str(source)]
            with patch.object(sys, 'argv', argv), patch('sys.stderr'), self.assertRaises(SystemExit):
                parse_workload_args()
            with patch.object(sys, 'argv', argv + ['--capture-pre-context']):
                self.assertEqual(parse_workload_args().feature_graph, source)

    def test_policy_context_uses_native_compiler_and_retains_failures(self) -> None:
        snapshot = {'schema_version': 1, 'scope': 'native_policy_snapshot_not_runtime_applicability',
                    'load': {'admitted': 1, 'skipped_non_eq': 0, 'failed': 0}, 'rules': [{'placement': 'cbo'}]}
        good = subprocess.CompletedProcess([], 0, json.dumps(snapshot), '')
        failed = subprocess.CompletedProcess([], 1, '', 'unknown rule')
        with patch('ml_orca.collect.run_workload_comparison.run', side_effect=[good, failed]) as execute:
            result = collect_policy_context(Path('audit'), Path('rules'), {'default': None, 'off': Path('off.policy')}, 60)
            self.assertEqual(execute.call_args_list[0].args[0], ['audit', '--policy-snapshot', 'rules'])
            self.assertEqual(execute.call_args_list[1].args[0][-1], 'off.policy')
            self.assertEqual(result['default']['snapshot'], snapshot)
            self.assertEqual(result['off']['status'], 'error')
            self.assertIsNone(result['off']['snapshot'])
        snapshot['load']['failed'] = 1
        with patch('ml_orca.collect.run_workload_comparison.run', return_value=subprocess.CompletedProcess([], 0, json.dumps(snapshot), '')):
            self.assertEqual(collect_policy_context(Path('a'), Path('r'), {'x': None}, 60)['x']['status'], 'partial')
        for invalid in ('{}', 'null', 'invalid'):
            with patch('ml_orca.collect.run_workload_comparison.run', return_value=subprocess.CompletedProcess([], 0, invalid, '')):
                self.assertEqual(collect_policy_context(Path('a'), Path('r'), {'x': None}, 60)['x']['status'], 'error')
        with patch('ml_orca.collect.run_workload_comparison.run', side_effect=subprocess.TimeoutExpired('audit', 60)):
            self.assertEqual(collect_policy_context(Path('a'), Path('r'), {'x': None}, 60)['x']['status'], 'error')

    def test_stats_requests_use_native_parser_and_retain_failures(self) -> None:
        from ml_orca.collect.run_workload_comparison import collect_stats_requests
        snapshot = {'schema_version': 1, 'scope': 'native_stats_requests_not_runtime_resolution',
                    'experiment': 'input', 'discover': True, 'requests': [
                        {'relations': [], 'expression': 'a'*16, 'operator': 'CLogicalGet', 'requested_rows': 12.25}]}
        good = subprocess.CompletedProcess([], 0, json.dumps(snapshot), '')
        failed = subprocess.CompletedProcess([], 1, '', 'invalid rows')
        with patch('ml_orca.collect.run_workload_comparison.run', side_effect=[good, failed]) as execute:
            result = collect_stats_requests(Path('audit'), [Path('a.yaml'), Path('bad.yaml')], 60)
            self.assertEqual(execute.call_args_list[0].args[0], ['audit', '--stats-requests', 'a.yaml'])
            self.assertEqual(result['0']['snapshot'], snapshot)
            self.assertEqual(result['1']['status'], 'error')
            self.assertEqual(result['1']['error'], 'invalid rows')
            self.assertIsNone(result['1']['snapshot'])
        for invalid in ({}, None, {**snapshot, 'scope': 'runtime_targets'},
                        {**snapshot, 'schema_version': True}, {**snapshot, 'requests': [None]},
                        *[{**snapshot, 'requests': [{**snapshot['requests'][0], 'requested_rows': rows}]}
                          for rows in (None, True, 0, float('nan'), float('inf'))]):
            with patch('ml_orca.collect.run_workload_comparison.run', return_value=
                       subprocess.CompletedProcess([], 0, json.dumps(invalid), '')):
                self.assertEqual(collect_stats_requests(Path('audit'), [Path('a')], 60)['0']['status'], 'error')
        with patch('ml_orca.collect.run_workload_comparison.run', side_effect=subprocess.TimeoutExpired('audit', 60)):
            self.assertEqual(collect_stats_requests(Path('audit'), [Path('a')], 60)['0']['status'], 'error')
        self.assertEqual(collect_stats_requests(Path('audit'), [], 60), {})

    def test_policy_learning_records_separate_features_labels_and_failures(self) -> None:
        from copy import deepcopy
        import zlib
        from ml_orca.data.export_policy_learning_samples import policy_samples, read_snapshot
        identity = 'a'*16
        receipt = {'capture': 'before_server_start', 'frozen_at_utc': '2026-09-12T00:00:00+00:00',
                   'snapshot': {'path': 'graph.json', 'size': 1, 'crc32': 'x'}}
        graph = {'nodes': [{'rule_hash': identity}]}
        sql = 'SELECT 1'
        rows = [{'rule_hash': identity, 'enabled': True, 'placement': 'cbo'}]
        context = {'status': 'ok', 'capture_input_endpoints_equal': True, 'feature_graph': receipt,
                   'catalog': {'captured_at': '2026-09-12T00:00:01+00:00'},
                   'resolved_policies': {a: {'status': 'ok', 'snapshot': {'rules': rows}}
                                         for a in ('default', 'bounded')}}
        arms = ['default', 'bounded']
        samples = [{'phase': phase, 'block': block, 'scenario': scenario, 'arm': arm, 'status': 'ok',
                    'optimizer': 'pg_orca', 'comparison_exclusions': [], 'planning_ms': 2., 'execution_ms': 3.}
                   for phase, block, scenario, arm in timing_schedule(1, 2, 1, 13, arms)]
        result = {'workload': 'w', 'query': 'q.sql', 'query_crc32': f'{zlib.crc32(sql.encode()):08x}',
                  'feature_graph': receipt, 'pre_workload_context': {'input_endpoints_equal': True},
                  'artifact_provenance': {'endpoints_equal': True},
                  'postgres_oracle': {'mode_result_equal': {'policy:0:' + a: True for a in arms}},
                  'policy_comparison': {'scope': 'complete_policy_not_individual_rule_effect', 'arms': arms,
                      'scenarios': [{'stats_experiment': None, 'arms': {
                          a: {'plan_rc': 0, 'rows_rc': 0, 'optimizer': 'pg_orca'} for a in arms}}],
                      'timing': {'repeats': 2, 'warmups': 1, 'seed': 13, 'samples': samples}}}
        records = policy_samples(result, context, sql, graph)
        self.assertEqual(len(records), 2)
        self.assertTrue(all(r['admission']['feature_integrity_verified'] for r in records))
        self.assertFalse(any(r['admission']['model_training_eligible'] for r in records))
        self.assertEqual([r['response']['planning_ms_median'] for r in records], [2., 2.])
        self.assertNotIn('timing_samples', records[0]['inputs'])
        self.assertNotIn('search', records[0]['response'])
        injected, inputs = deepcopy(result), deepcopy(context)
        injected['policy_comparison']['scenarios'][0]['stats_experiment'] = '/request.yaml'
        inputs.update(input_files={'stats:0': {'path': '/request.yaml'}},
                      stats_experiment_documents={'0': 'experiment: input\ncardinalities:\n'},
                      stats_experiment_requests={'0': {'status': 'ok', 'snapshot': {
                          'schema_version': 1, 'scope': 'native_stats_requests_not_runtime_resolution',
                          'experiment': 'input', 'discover': False, 'requests': []}}})
        parsed = policy_samples(injected, inputs, sql, graph)
        self.assertTrue(all(r['admission']['feature_integrity_verified'] for r in parsed))
        self.assertEqual(parsed[0]['inputs']['stats_experiment_requests'], inputs['stats_experiment_requests']['0']['snapshot'])
        self.assertTrue(all(r['inputs']['graph_snapshot'] == receipt['snapshot'] for r in parsed))
        inputs['stats_experiment_requests']['0']['status'] = 'error'
        failed_requests = policy_samples(injected, inputs, sql, graph)
        self.assertTrue(all('native_stats_requests_not_verified' in r['admission']['feature_exclusions']
                            and r['inputs']['stats_experiment_requests'] is None for r in failed_requests))
        with_search = policy_samples(result, context, sql, graph, include_search=True)
        self.assertEqual([r['inputs'] for r in with_search], [r['inputs'] for r in records])
        self.assertEqual([r['admission'] for r in with_search], [r['admission'] for r in records])
        for row, original in zip(with_search, records):
            search = row['response']['search']
            self.assertFalse(search['terminal_quality']['available'])  # No trace is not zero cost.
            self.assertFalse(search['work']['complete'])
            self.assertIsNone(search['progress']['points'])
            for name in ('cost_origin_audit', 'physical_plan_source_audit'):
                self.assertFalse(search['trace_audits'][name]['complete'])
                self.assertTrue(search['trace_audits'][name]['exclusions'])
                self.assertEqual(set(search['trace_audits'][name]), {'complete', 'exclusions'})
            self.assertEqual({k: v for k, v in row['response'].items() if k != 'search'}, original['response'])
        settings = deepcopy(context)
        settings['settings_sql'] = {a: "SET pg_orca.dsl_rule_policy_path='" + a + ".policy';\n" for a in arms}
        untimed = deepcopy(result)
        untimed['policy_comparison']['timing'] = {}
        search_only = policy_samples(untimed, settings, sql, graph, include_search=True)
        self.assertTrue(all(r['response']['search']['validation']['complete'] for r in search_only))
        self.assertTrue(all(r['response']['status'] == 'incomplete' for r in search_only))
        untimed['postgres_oracle']['mode_result_equal']['policy:0:default'] = False
        invalid = policy_samples(untimed, settings, sql, graph, include_search=True)
        self.assertIn('independent_postgres_check_failed', invalid[0]['response']['search']['validation']['exclusions'])
        self.assertTrue(invalid[1]['response']['search']['validation']['complete'])
        changed = deepcopy(result)
        changed['policy_comparison']['scenarios'][0]['arms']['default']['future_memo_groups'] = 999
        self.assertEqual(policy_samples(changed, context, sql, graph), records)
        reference_failed = deepcopy(result)
        reference_failed['policy_comparison']['scenarios'][0]['arms']['default']['plan_rc'] = 124
        for sample in reference_failed['policy_comparison']['timing']['samples']:
            sample.update(comparison_exclusions=['default:plan_timeout'], diagnostic_plan_matches=True)
        recovered = policy_samples(reference_failed, context, sql, graph)
        self.assertEqual([r['response']['status'] for r in recovered], ['incomplete', 'complete'])
        self.assertEqual(recovered[1]['response']['planning_ms_median'], 2.)
        self.assertTrue(recovered[1]['response']['timing_samples'][0]['comparison_exclusions'])
        for reason in ('arm:rows_error', 'diagnostic_plan_mismatch', 'injection_target_mismatch',
                       'unknown_error', 'default:rows_error'):
            bad = deepcopy(reference_failed)
            sample = next(s for s in bad['policy_comparison']['timing']['samples'] if s['arm'] == 'bounded')
            sample['comparison_exclusions'].append(reason)
            self.assertEqual(policy_samples(bad, context, sql, graph)[1]['response']['status'], 'incomplete')
        bad = deepcopy(reference_failed)
        for sample in bad['policy_comparison']['timing']['samples']:
            sample['diagnostic_plan_matches'] = False
        self.assertEqual(policy_samples(bad, context, sql, graph)[1]['response']['status'], 'incomplete')
        failed = deepcopy(result)
        sample = failed['policy_comparison']['timing']['samples'][0]
        sample.update(status='timeout', planning_ms=None, execution_ms=None)
        failed_records = policy_samples(failed, context, sql, graph)
        bad = next(r for r in failed_records if r['unit']['policy'] == sample['arm'])
        self.assertEqual(len(failed_records), 2)
        self.assertEqual(bad['response']['status'], 'incomplete')
        self.assertIsNone(bad['response']['planning_ms_median'])
        self.assertTrue(bad['response']['timing_samples'])
        self.assertEqual([r['inputs'] for r in failed_records], [r['inputs'] for r in records])
        for bad_result, bad_context, bad_sql, bad_graph in (
                ({**result, 'artifact_provenance': {'endpoints_equal': False}}, context, sql, graph),
                (result, {**context, 'feature_graph': {}}, sql, graph),
                (result, context, 'SELECT 2', graph), (result, context, sql, {'nodes': []}),
                (result, {**context, 'catalog': {'captured_at': '2026-09-11T00:00:00+00:00'}}, sql, graph)):
            bad_records = policy_samples(bad_result, bad_context, bad_sql, bad_graph)
            self.assertFalse(any(r['admission']['feature_integrity_verified'] for r in bad_records))
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'snapshot'
            path.write_bytes(b'original')
            snapshot = artifact_snapshot({'input': path})['input']
            self.assertEqual(read_snapshot(snapshot), b'original')
            path.write_bytes(b'modified')
            with self.assertRaises(ValueError):
                read_snapshot(snapshot)

    def test_complete_policy_cli_and_result_scope(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'policy'
            path.write_text('# native defaults\n')
            specs = [f'baseline={path}', f'candidate={path}']
            self.assertEqual(list(parse_comparison_policies(specs)), ['baseline', 'candidate'])
            copies = write_profile_policies(Path(temporary), SimpleNamespace(
                comparison_policies=parse_comparison_policies(specs)))
            path.write_text('# changed after capture\n')
            self.assertTrue(all(p.read_text() == '# native defaults\n' for p in copies.values()))
            for invalid in (specs[:1], [*specs, specs[0]], [f'../bad={path}', specs[0]],
                            [f'native={path}', specs[0]], ['missing=/missing', specs[0]]):
                with self.assertRaises(ValueError):
                    parse_comparison_policies(invalid)
            argv = ['runner', '--pg-config', 'pg_config', '--audit-bin', 'audit',
                    '--compare-policy', specs[0], '--compare-policy', specs[1], '--timing-repeats', '2']
            with patch.object(sys, 'argv', argv):
                self.assertIsNone(parse_workload_args().profile_rule)
            for extra in (['--profile-rule', '0'*16], ['--jobs', '2'], ['--dro-describe']):
                with patch.object(sys, 'argv', argv + extra), patch('sys.stderr'), self.assertRaises(SystemExit):
                    parse_workload_args()
        failed = {'plan_rc': 124}
        profile = {'scenarios': [{'arms': {'baseline': {}, 'candidate': failed}}]}
        result = {'modes': {}, 'stats_experiments': [], 'rule_profile': None, 'policy_comparison': profile}
        self.assertIs(policy_experiment(result), profile)
        self.assertIn(failed, all_mode_results(result))

    def test_sweep_plot_does_not_turn_invalid_samples_into_zero(self) -> None:
        manifest = {"targets": [{"fingerprint": "f", "operator": "CLogicalGet"}], "points": [
            {"file": "one.yaml", "factors": [1], "requested_rows": [10], "design": "control"},
            {"file": "missing.yaml", "factors": [2], "requested_rows": [20], "design": "one_at_a_time"},
        ]}
        run = {"optimizer": "pg_orca", "plan_rc": 0, "rows_rc": 0, "rows_hash": "same",
               "experiment_outcomes": [{"optimizer_cost": 2, "memo_group_expressions": 3,
                                        "rule_applications": 0, "stats_targets": [
                   {"fingerprint": "f", "operator": "CLogicalGet", "selector_kind": "expression",
                    "selector": "f", "requested_rows": 10, "consumed": True}]}],
               "dsl_observability": {"rules": {"rule": {"binding_attempts": 4}}}}
        comparison = {"modes": {"replacement": run}, "stats_experiments": [
            {"path": "/tmp/one.yaml", "modes": {"replacement": run},
             "comparisons": {"replacement": {"plan_comparison": "identical"}}}]}
        points = measured_points(manifest, comparison, Path("/tmp"), "replacement")
        self.assertEqual(points[0]["binding_attempts"], 4)
        self.assertEqual(points[1]["status"], "missing")
        self.assertIsNone(points[1]["binding_attempts"])
        manifest["points"][0]["requested_rows"] = [11]
        point = measured_points(manifest, comparison, Path("/tmp"), "replacement")[0]
        self.assertEqual(point["status"], "manifest_target_mismatch")
        self.assertIsNone(point["optimizer_cost"])
        run["plan_rc"] = 124
        self.assertEqual(measured_points(manifest, comparison, Path("/tmp"), "replacement")[0]["status"],
                         "plan_timeout")

    def test_stats_sweep_design_is_bounded_and_reproducible(self) -> None:
        points = sweep_points(2, [0.25, 1, 4], 4, 7)
        self.assertEqual(len(points), 11)  # control + 4 local + 2 common + 4 joint
        self.assertEqual(points, sweep_points(2, [4, 0.25, 1, 1], 4, 7))
        self.assertNotEqual(points, sweep_points(2, [0.25, 1, 4], 4, 8))
        for point in points[1:5]:
            self.assertEqual(sum(f != 1 for f in point["factors"]), 1)
        for dimension in range(2):
            strata = [int((math.log(p["factors"][dimension]) - math.log(0.25))
                          / math.log(16) * 4) for p in points[-4:]]
            self.assertEqual(sorted(strata), list(range(4)))
        self.assertEqual(len(sweep_points(20, [0.25, 1, 4], 8, 0)), 51)
        self.assertEqual(len(sweep_points(1, [1], 8, 0)), 1)
        for factors in ([], [0], [-1], [float("nan")], [float("inf")]):
            with self.assertRaises(ValueError):
                sweep_points(2, factors, 4, 0)
        with self.assertRaises(ValueError):
            sweep_points(2, [0.25, 4], -1, 0)

    def test_stats_sweep_freezes_trace_rows_and_refuses_ambiguous_baselines(self) -> None:
        fingerprint = "0123456789abcdef"
        event = {"kind": "stats_observation", "experiment": "discovery",
                 "operator": "CLogicalGet", "fingerprint": fingerprint, "native_rows": 10}
        outcome = {"kind": "experiment_outcome", "experiment": "discovery", "stats_targets": []}
        records = [event, outcome]
        targets = discovery_targets([event, event, outcome], [fingerprint])
        self.assertEqual(targets[0]["baseline_rows"], 10)
        for invalid in ([event], [event, outcome, outcome],
                        [*records, {**event, "native_rows": 11}],
                        [*records, {**event, "experiment": "different"}],
                        [*records, {"kind": "stats_injection"}],
                        [{**event, "native_rows": 0}, outcome]):
            with self.assertRaises(ValueError):
                discovery_targets(invalid, [fingerprint])
        with self.assertRaises(ValueError):
            discovery_targets(records, ["fedcba9876543210"])
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            trace = root / "source.trace"
            trace.write_text("\n".join("DSL_TRACE " + json.dumps(r) for r in records))
            output = root / "sweep"
            manifest = write_sweep(trace, output, [fingerprint], [0.25, 4], 0, 7)
            import gzip
            compressed = trace.with_suffix('.trace.gz')
            compressed.write_bytes(gzip.compress(trace.read_bytes()))
            archived = write_sweep(compressed, root / 'compressed', [fingerprint], [0.25, 4], 0, 7)
            self.assertEqual(archived['targets'], manifest['targets'])
            self.assertEqual(archived['points'], manifest['points'])
            self.assertEqual([p["requested_rows"] for p in manifest["points"]], [[10], [2.5], [40]])
            self.assertIn("    rows: 2.5\n", (output / manifest["points"][1]["file"]).read_text())
            self.assertEqual(json.loads((output / "manifest.json").read_text()), manifest)
            self.assertEqual(manifest["sampling_measure"]["factor_bounds"], [0.25, 4])
            self.assertEqual(manifest["sampling_measure"]["estimation_subset"], "log_latin_hypercube")
            with self.assertRaises(FileExistsError):
                write_sweep(trace, output, [fingerprint], [0.25, 4], 0, 7)
            with self.assertRaises(ValueError):
                write_sweep(trace, root / "overflow", [fingerprint], [1e250], 0, 7)
            self.assertFalse((root / "overflow").exists())
            with self.assertRaisesRegex(ValueError, "instead of clamping"):
                write_sweep(trace, root / "subunit", [fingerprint], [0.05], 0, 7)
            self.assertFalse((root / "subunit").exists())
            actual = root / "actual.json"
            measured = {"baseline_kind": "measured_actual_rows", "targets": [
                {"fingerprint": fingerprint, "operator": "CLogicalGet", "actual_rows": 40,
                 "sql": "SELECT * FROM t", "status": "ok"}]}
            actual.write_text(json.dumps(measured))
            truth = write_sweep(trace, root / "truth", [fingerprint], [0.25, 4], 0, 7, actual)
            self.assertEqual(truth["baseline_kind"], "measured_actual_rows")
            self.assertEqual(truth["targets"][0]["native_rows"], 10)
            self.assertEqual([p["requested_rows"] for p in truth["points"]], [[40], [10], [160]])
            measured["targets"][0]["actual_rows"] = 0
            actual.write_text(json.dumps(measured))
            with self.assertRaises(ValueError):
                write_sweep(trace, root / "zero", [fingerprint], [1], 0, 7, actual)

    def test_coupled_stats_coordinates_preserve_nested_input_ratios(self):
        parent, child = '0123456789abcdef', 'fedcba9876543210'
        records = [{'kind': 'stats_observation', 'experiment': 'discovery',
                    'operator': operator, 'fingerprint': fingerprint, 'native_rows': rows}
                   for operator, fingerprint, rows in [('CLogicalSelect', parent, 6), ('CLogicalGet', child, 8)]]
        records.append({'kind': 'experiment_outcome', 'experiment': 'discovery', 'stats_targets': []})
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            trace = root / 'source.trace'
            trace.write_text('\n'.join('DSL_TRACE ' + json.dumps(r) for r in records))
            grouped = write_sweep(trace, root / 'coupled', [parent, child], [.25, 4], 0, 7,
                                  coordinate_groups=[[child, parent]])
            self.assertEqual([p['requested_rows'] for p in grouped['points']], [[6, 8], [1.5, 2], [24, 32]])
            self.assertEqual([p['coordinate_factors'] for p in grouped['points']], [[1], [.25], [4]])
            self.assertEqual(grouped['sampling_measure']['space'], 'declared_coordinate_groups_not_individual_targets')
            for groups in ([], [[parent]], [[parent, child], [child]], [[parent, 'bad']], [[], [parent, child]]):
                with self.assertRaisesRegex(ValueError, 'partition'):
                    write_sweep(trace, root / 'invalid', [parent, child], [1], 0, 7, coordinate_groups=groups)
                self.assertFalse((root / 'invalid').exists())

    def test_cohort_sweep_samples_observed_inputs_without_rule_outcomes(self) -> None:
        event = {"kind": "stats_observation", "experiment": "discovery", "operator": "CLogicalGet",
                 "fingerprint": "0123456789abcdef", "native_rows": 10}
        other = {**event, "operator": "CLogicalCTEConsumer", "fingerprint": "fedcba9876543210", "native_rows": 2}
        records = [event, other, {**event, "operator": "CLogicalInnerJoin", "fingerprint": "0000000000000000"},
                   {"kind": "experiment_outcome", "experiment": "discovery", "stats_targets": []}]
        target, size = sampled_input_target(records, "seed")
        self.assertEqual(size, 2)
        self.assertEqual((target, size), sampled_input_target(list(reversed(records)), "seed"))
        self.assertEqual((target, size), sampled_input_target([*records, event], "seed"))
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = root / "tpch/q"
            source.mkdir(parents=True)
            (source / "stats-1.replacement.trace").write_text("\n".join("DSL_TRACE " + json.dumps(r) for r in records))
            (source / "comparison.json").write_text(json.dumps({"query_crc32": "abc"}))
            cohort = {"queries": [{"query": "tpch/q", "family": "f", "query_crc32": "abc", "selected": True, "split": "discovery"}]}
            path = root / "cohort.json"
            path.write_text(json.dumps(cohort))
            suite = write_cohort_sweeps(path, root, root / "configs", [0.5, 1, 2], 7, None)
            self.assertEqual(suite["queries"][0]["input_probability"], 0.5)
            manifest = json.loads(Path(suite["queries"][0]["manifest"]).read_text())
            self.assertEqual(len(manifest["points"]), 3)
            cohort["queries"][0]["split"] = "holdout"
            path.write_text(json.dumps(cohort))
            with self.assertRaisesRegex(ValueError, "discovery"):
                write_cohort_sweeps(path, root, root / "bad", [1], 7, None)
            self.assertFalse((root / "bad").exists())

    def test_injection_order_and_paired_rule_sweep_fail_closed(self) -> None:
        row = {"kind": "rule_candidate", "placement": "cbo", "rule_hash": "r", "sequence": 1,
               "status": "match_rejected", "evaluated": True, "memo_outcome": None, "direct_insertions": None,
               "input_context": {"root": {"stats_source": "missing"}}}
        injection = {"kind": "stats_injection", "experiment": "exp", "fingerprint": "f",
                     "operator": "CLogicalGet", "rows": 10}
        audit = {"complete": True, "rows": [row], "exclusions": []}
        self.assertEqual(injection_order([row, injection], audit)["attempts_after_first_injection"], 0)
        self.assertEqual(injection_order([injection, row], audit)["attempts_after_first_injection"], 1)
        self.assertIsNone(injection_order([row], audit)["attempts_after_first_injection"])
        with self.assertRaisesRegex(ValueError, "sequences"):
            injection_order([{**row, "rule_hash": "other"}], audit)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for index, factor in enumerate((1, 2), 1):
                events = [row, {**injection, "rows": factor * 10}]
                (root / f"stats-{index}.replacement.trace").write_text("\n".join("DSL_TRACE " + json.dumps(r) for r in events))
                (root / f"stats-{index}.replacement.plan.json").write_text('[{"Plan":{"Node Type":"Result"}}]')
            manifest = {"targets": [{"fingerprint": "f", "operator": "CLogicalGet"}], "points": [
                {"file": f"{factor}.yaml", "factors": [factor], "requested_rows": [factor * 10],
                 "design": "control" if factor == 1 else "one_at_a_time"} for factor in (1, 2, 4)]}
            experiments = []
            for factor in (1, 2):
                run = {"plan_rc": 0, "rows_rc": 0, "rows_hash": "same", "optimizer": "pg_orca",
                       "candidate_events": [row], "dsl_observability": {"rules": {}},
                       "experiment_outcomes": [{"experiment": "exp", "memo_group_expressions": 8,
                           "stats_targets": [{"operator": "CLogicalGet", "fingerprint": "f", "selector": "f",
                           "selector_kind": "expression", "requested_rows": factor * 10, "consumed": True}]}]}
                experiments.append({"path": str(root / f"{factor}.yaml"), "modes": {"replacement": run},
                                    "comparisons": {"replacement": {"plan_comparison": "identical"}}})
            comparison = {"stats_experiments": experiments, "modes": {"replacement": run}}
            with patch("ml_orca.trace.profile_rule_candidates.candidate_evidence", return_value=audit) as evaluator:
                points = sweep_candidate_evidence(manifest, comparison, root, root)
                self.assertEqual([p["status"] for p in points], ["ok", "ok", "missing"])
                self.assertEqual(points[1]["rule_deltas"]["r"]["attempts"], 0)
                self.assertTrue(points[1]["stage_path_equal_to_control"])
                self.assertIsNone(points[2]["rules"])
                self.assertFalse(points[2]["paired"])
                changed = {**row, "status": "constraint_rejected", "failed_constraint": "AttrsSub"}
                experiments[1]["modes"]["replacement"]["candidate_events"] = [changed]
                (root / "stats-2.replacement.trace").write_text("\n".join("DSL_TRACE " + json.dumps(r)
                    for r in [changed, {**injection, "rows": 20}]))
                evaluator.side_effect = lambda run: {**audit, "rows": run["candidate_events"]}
                points = sweep_candidate_evidence(manifest, comparison, root, root)
                self.assertFalse(points[1]["stage_path_equal_to_control"])
                self.assertEqual(points[1]["rule_deltas"]["r"]["match_rejected"], -1)
                self.assertEqual(points[1]["rule_deltas"]["r"]["constraint:AttrsSub"], 1)
                # Joint sweeps must consume every coordinate, including unchanged ones.
                manifest["targets"].append({"fingerprint": "g", "operator": "CLogicalGet"})
                for point in manifest["points"]:
                    point["factors"].append(1)
                    point["requested_rows"].append(5)
                for index, experiment in enumerate(experiments, 1):
                    mode = experiment["modes"]["replacement"]
                    mode["experiment_outcomes"][0]["stats_targets"].append({
                        "operator": "CLogicalGet", "fingerprint": "g", "selector": "g",
                        "selector_kind": "expression", "requested_rows": 5, "consumed": True})
                    trace = root / f"stats-{index}.replacement.trace"
                    trace.write_text(trace.read_text() + "\nDSL_TRACE " + json.dumps(
                        {**injection, "fingerprint": "g", "rows": 5}))
                points = sweep_candidate_evidence(manifest, comparison, root, root)
                self.assertEqual([p["status"] for p in points], ["ok", "ok", "missing"])
                trace = root / "stats-2.replacement.trace"
                trace.write_text(trace.read_text().rsplit("\n", 1)[0])
                points = sweep_candidate_evidence(manifest, comparison, root, root)
                self.assertEqual(points[1]["status"], "invalid_trace")
                self.assertFalse(points[1]["paired"])
                # A failed control excludes every paired response, not just 1x.
                experiments[0]["modes"]["replacement"]["plan_rc"] = 124
                points = sweep_candidate_evidence(manifest, comparison, root, root)
                self.assertFalse(any(p["paired"] for p in points))

    def test_binding_origin_edges_retain_attempts_and_instance_paths(self) -> None:
        candidate = {"sequence": 1, "rule_hash": "b", "status": "match_rejected", "evaluated": True}
        edge = {"kind": "rule_edge", "engine": "pgorca", "scheduler": "cbo", "src_rule": "a", "dst_rule": "b",
                "target_path": "r", "src_target_path": "r", "dst_source_path": None, "dst_binding_path": "r/0",
                "path_kind": "source_binding_expression", "candidate_status": "match_rejected",
                "dst_candidate_sequence": 1, "binding_edge_sequence": 1, "binding_group": 2,
                "binding_group_expression": 1, "evidence": "runtime_observed", "relation": "binding_observed",
                "producer_relation": "memo_consumes"}
        final = {"binding_edge_trace_version": 1, "binding_origin_edges": 1}
        run = {"experiment_outcomes": [final], "rule_edges": [edge]}
        with patch("ml_orca.trace.profile_rule_candidates.candidate_evidence", return_value={
                "complete": True, "exclusions": [], "rows": [candidate]}):
            self.assertTrue(binding_origin_evidence(run)["complete"])
            for change, error in (({"dst_candidate_sequence": 2}, "unresolved_binding_edge_candidate"),
                                  ({"binding_edge_sequence": 2}, "binding_edge_sequence_gap_or_duplicate"),
                                  ({"dst_source_path": "r/0"}, "binding_path_mislabeled_as_template"),
                                  ({"relation": "memo_consumes"}, "invalid_binding_edge_relation")):
                evidence = binding_origin_evidence({**run, "rule_edges": [{**edge, **change}]})
                self.assertFalse(evidence["complete"])
                self.assertIn(error, evidence["exclusions"])
            self.assertFalse(binding_origin_evidence({**run, "rule_edges": []})["complete"])
            self.assertFalse(binding_origin_evidence({**run, "experiment_outcomes": [{}]})["complete"])
            # One bound position may have several observed generators; a
            # duplicate generator is not the inserter and is not a new node.
            multi = [{**edge, "producer_outcome": "memo_inserted"},
                     {**edge, "src_rule": "c", "producer_outcome": "memo_duplicate",
                      "binding_edge_sequence": 2}]
            extended = {"experiment_outcomes": [{"binding_edge_trace_version": 2,
                                                  "binding_origin_edges": 2}], "rule_edges": multi}
            evidence = binding_origin_evidence(extended)
            self.assertTrue(evidence["complete"], evidence)
            self.assertNotIn("duplicate_candidate_producers", evidence["not_included"])
            multi[1]["src_rule"] = "a"
            self.assertTrue(binding_origin_evidence(extended)["complete"])
            multi[1]["producer_outcome"] = "memo_inserted"
            self.assertIn("duplicate_binding_position", binding_origin_evidence(extended)["exclusions"])
            multi[1]["producer_outcome"] = "unknown"
            self.assertIn("invalid_binding_producer_outcome", binding_origin_evidence(extended)["exclusions"])
            multi[1]["producer_outcome"] = "memo_rehashed"
            self.assertIn("invalid_binding_producer_outcome", binding_origin_evidence(extended)["exclusions"])
            extended["experiment_outcomes"][0]["binding_edge_trace_version"] = 3
            inherited = binding_origin_evidence(extended)
            self.assertTrue(inherited["complete"], inherited)
            self.assertNotIn("origins_coalesced_by_later_group_rehash", inherited["not_included"])
        base = {"nodes": [{"rule_hash": "a"}, {"rule_hash": "b"}], "edges": []}
        graph = merge_graph(base, [edge, edge, {**edge, "dst_binding_path": "r/1"}])
        self.assertEqual(len(graph["edges"]), 2)
        self.assertEqual(graph["edges"][0]["candidate_status_counts"], {"match_rejected": 2})
        self.assertIsNone(graph["edges"][0]["dst_source_path"])
        self.assertIn("r->r/0 x2", render_dot(graph))
        graph = merge_graph(base, [{**edge, "producer_outcome": "memo_inserted"},
                                   {**edge, "producer_outcome": "memo_duplicate"}])
        self.assertEqual(len(graph["edges"]), 2)
        inherited_graph = merge_graph(graph, [{**edge, "producer_outcome": "memo_rehashed"}])
        self.assertEqual(len(inherited_graph["edges"]), 3)
        self.assertIn("memo_rehashed", render_dot(inherited_graph))
        inherited_graph['nodes'].append({'rule_hash': 'isolated'})
        counts = graph_counts(inherited_graph)
        self.assertEqual(counts['rules'], 3)
        self.assertEqual(counts['position_evidence_edges'], 3)
        self.assertEqual(counts['directed_rule_pairs'], 1)
        with self.assertRaisesRegex(ValueError, 'known edge endpoints'):
            graph_counts({**inherited_graph, 'nodes': [{'rule_hash': 'a'}]})

    def test_query_edge_support_does_not_duplicate_query_credit(self) -> None:
        edge = {'engine': 'pgorca', 'kind': 'rule_edge', 'src_rule': 'a', 'dst_rule': 'b'}
        runs = [('x', {'case_id': '1', 'complete': True,
                       'edges': [edge] * 100 + [{**edge, 'dst_binding_path': 'r/1'}]}),
                ('x', {'case_id': '2', 'complete': False,
                       'edges': [{**edge, 'candidate_status': 'ready_cbo',
                                  'dst_memo_outcome': 'memo_duplicate'}] * 2}),
                ('y', {'case_id': '1', 'complete': True, 'edges': []})]
        report = query_edge_support(runs)
        row = report['pairs'][0]
        self.assertEqual((report['query_units'], report['complete_query_units']), (3, 2))
        self.assertEqual((row['query_support'], row['complete_query_support']), (2, 1))
        self.assertEqual((row['event_count'], row['max_events_per_query']), (103, 101))
        self.assertEqual(row['dataset_query_support'], {'x': 2})
        self.assertEqual(row['events_without_candidate_status'], 101)
        self.assertEqual(row['candidate_status_query_support'], {'ready_cbo': 1})
        self.assertEqual(row['candidate_status_event_counts'], {'ready_cbo': 2})
        self.assertEqual(row['dst_memo_outcome_query_support'], {'memo_duplicate': 1})
        self.assertEqual(row['dst_memo_outcome_event_counts'], {'memo_duplicate': 2})
        self.assertEqual(query_edge_support([])['pairs'], [])
        with self.assertRaisesRegex(ValueError, 'duplicate discovery query'):
            query_edge_support(runs + [runs[0]])
        # Position and producer variants remain in the original records/graph.
        self.assertEqual(len(runs[0][1]['edges']), 101)

    def test_runtime_rule_edges_merge_as_multigraph_evidence(self) -> None:
        base = {
            "schema_version": 1,
            "nodes": [
                {
                    "rule_id": 1,
                    "rule_hash": "a",
                    "source_root": "Filter",
                    "target_root": "Input",
                },
                {
                    "rule_id": 2,
                    "rule_hash": "b",
                    "source_root": "Proj",
                    "target_root": "Proj",
                },
            ],
            "edges": [
                {
                    "src_rule": "a",
                    "dst_rule": "b",
                    "target_path": "r",
                    "evidence": "static_template",
                }
            ],
            "unresolved_inputs": [],
        }
        event = {
            "kind": "rule_edge",
            "engine": "pgorca",
            "scheduler": "rbo",
            "src_rule": "a",
            "dst_rule": "b",
            "target_path": "r/0",
            "path_kind": "instantiated_expression",
            "binding_path": "r/1",
            "evidence": "runtime_observed",
            "relation": "followed_by",
        }

        graph = merge_graph(base, [event, event])

        self.assertEqual(graph["schema_version"], 2)
        self.assertEqual(len(graph["edges"]), 2)
        self.assertEqual(graph["edges"][1]["observations"], 2)
        self.assertEqual(graph["edges"][1]["src_target_path"], "r/0")
        self.assertEqual(graph["edges"][1]["dst_source_path"], "r")
        self.assertEqual(
            graph["edges"][1]["binding_path_counts"], {"r/1": 2}
        )
        dot = render_dot(graph)
        self.assertIn("color=blue", dot)
        self.assertIn(r"followed_by\\nrbo:r/0->r x2", dot)
        with self.assertRaisesRegex(ValueError, "unknown rule"):
            merge_graph(base, [{**event, "dst_rule": "missing"}])

        with tempfile.TemporaryDirectory() as temporary:
            artifact = Path(temporary) / "query" / "replacement.plan"
            artifact.parent.mkdir()
            artifact.write_text(
                'LOG: DSL_TRACE {"kind":"rule_edge","engine":"pgorca"}\n',
                encoding="utf-8",
            )
            ignored = artifact.with_suffix(".json")
            ignored.write_text('{"kind":"rule_edge"}\n', encoding="utf-8")
            self.assertEqual(
                list(read_trace_inputs([Path(temporary)])),
                [{"kind": "rule_edge", "engine": "pgorca"}],
            )

    def test_rbo_candidate_set_adds_directed_order_edge(self) -> None:
        base = {
            "nodes": [
                {"rule_hash": "a", "source_root": "Filter"},
                {"rule_hash": "b", "source_root": "Filter"},
            ],
            "edges": [],
        }
        shared = {
            "kind": "rule_candidate",
            "engine": "pgorca",
            "experiment": "trial",
            "state_fingerprint": "state",
            "binding_fingerprint": "binding",
            "binding_path": "r/0",
            "placement": "rbo",
        }
        graph = merge_graph(
            base,
            [
                {**shared, "rule_hash": "a", "status": "applied_rbo"},
                {**shared, "rule_hash": "b", "status": "applicable_rbo"},
                {
                    "kind": "experiment_outcome",
                    "engine": "pgorca",
                    "experiment": "trial",
                },
            ],
        )

        self.assertEqual(graph["nodes"][0]["candidate_observations"], 1)
        self.assertEqual(
            graph["nodes"][1]["candidate_status_counts"],
            {"applicable_rbo": 1},
        )
        self.assertEqual(len(graph["edges"]), 1)
        self.assertEqual(graph["edges"][0]["relation"], "ordered_before")
        self.assertEqual(graph["edges"][0]["src_rule"], "a")
        self.assertEqual(graph["edges"][0]["dst_rule"], "b")

    def test_cbo_candidate_outcome_records_memo_acceptance(self) -> None:
        base = {
            "nodes": [{"rule_hash": "a", "source_root": "Filter"}],
            "edges": [],
        }
        candidate = {
            "kind": "rule_candidate",
            "engine": "pgorca",
            "experiment": "trial",
            "sequence": 3,
            "rule_hash": "a",
            "placement": "cbo",
            "status": "ready_cbo",
        }
        outcome = {
            "kind": "rule_candidate_outcome",
            "engine": "pgorca",
            "experiment": "trial",
            "candidate_sequence": 3,
            "rule_hash": "a",
            "status": "memo_inserted",
            "memo_version_before": 8,
            "memo_version_after": 10,
        }
        experiment_outcome = {
            "kind": "experiment_outcome",
            "engine": "pgorca",
            "experiment": "trial",
            "selected_plan_cbo_dsl_rules": {"a": 2},
        }

        graph = merge_graph(base, [candidate, outcome, experiment_outcome])

        self.assertEqual(
            graph["nodes"][0]["candidate_outcome_counts"],
            {"memo_inserted": 1},
        )
        self.assertEqual(graph["nodes"][0]["memo_version_delta_total"], 2)
        self.assertEqual(graph["nodes"][0]["selected_plan_observations"], 2)
        self.assertEqual(graph["nodes"][0]["selected_plan_queries"], 1)
        with self.assertRaisesRegex(ValueError, "no matching candidate"):
            merge_graph(base, [outcome])

    @patch("ml_orca.collect.run_workload_comparison.wait_ready", return_value=True)
    @patch("ml_orca.collect.run_workload_comparison.run")
    def test_workload_psql_retries_after_server_recovery(self, run, _ready) -> None:
        run.side_effect = [
            subprocess.CompletedProcess([], 2, "", "database system is in recovery mode"),
            subprocess.CompletedProcess([], 0, "ok", ""),
        ]

        stdout, _, returncode, _ = psql(Path("psql"), Path("/tmp"), 1, "db", "SELECT 1", 1)

        self.assertEqual((stdout, returncode), ("ok", 0))
        self.assertEqual(run.call_count, 2)

    def test_workload_comparison_preserves_xform_order_and_plan_reason(self) -> None:
        trace = (
            'TRACE,"Xform: CXformFirst\nAlternatives:\n0:\n"\n'
            'TRACE,"Xform: CXformSecond\nAlternatives:\n"\n'
            'TRACE,"Xform: CXformThird\nAlternatives:\n0:\n"\n'
        )
        left = {
            "Node Type": "Hash Join",
            "Plans": [
                {"Node Type": "Seq Scan", "Relation Name": "a"},
                {"Node Type": "Seq Scan", "Relation Name": "b"},
            ],
        }
        right = {
            "Node Type": "Hash Join",
            "Plans": [
                {"Node Type": "Seq Scan", "Relation Name": "b"},
                {"Node Type": "Seq Scan", "Relation Name": "a"},
            ],
        }

        self.assertEqual(produced_xforms(trace), ["CXformFirst", "CXformThird"])
        self.assertEqual(plan_difference(left, right), "join_order")
        right["Node Type"] = "Merge Join"
        self.assertEqual(plan_difference(left, right), "join_order")
        self.assertEqual(
            error_summary('TRACE,"large trace"\nERROR: timed out\n'),
            "ERROR: timed out",
        )
        self.assertIn(
            "Failed assertion",
            error_summary(
                "INFO:  pg_orca: falling back to standard planner\n"
                "DETAIL:  file.cpp:1: Failed assertion: value\n"
            ),
        )
        self.assertEqual(
            optimizer_name('[{"Plan": {}, "Optimizer": "pg_orca"}]'),
            "pg_orca",
        )
        self.assertEqual(optimizer_name('[{"Plan": {}}]'), "postgres")
        self.assertEqual(
            explain_times('[{"Plan": {}, "Planning Time": 1.25, "Execution Time": 2.5}]'),
            (1.25, 2.5),
        )
        self.assertEqual(
            optimization_time("[OPT]: Total Optimization Time: 17ms"), 17
        )
        self.assertTrue(server_failure("server closed the connection unexpectedly"))
        timings = timing_summary(
            [{"modes": {"native": {"value": value}}} for value in range(1, 101)],
            "native",
            "value",
        )
        self.assertEqual((timings["p50_ms"], timings["p95_ms"]), (50, 95))
        self.assertIn("SET optimizer_print_xform=off;", trace_settings("replacement", [], None))

    def test_workload_stats_experiment_is_query_local_and_recorded(self) -> None:
        self.assertIn(
            "RESET pg_orca.dsl_stats_experiment_path;",
            settings("native", [], None),
        )
        configured = settings("replacement", [], None, Path("/tmp/a'b.yml"))
        self.assertIn(
            "SET pg_orca.dsl_stats_experiment_path='/tmp/a''b.yml';",
            configured,
        )
        records = trace_records(
            'LOG: DSL_TRACE {"kind":"stats_injection","relations":"a",'
            '"native_rows":10,"rows":20}\n'
            'LOG: DSL_TRACE {"kind":"experiment_outcome",'
            '"experiment":"trial","optimizer_cost":1.5}\n'
        )
        self.assertEqual(records[0]["rows"], 20)
        self.assertEqual(records[1]["experiment"], "trial")

    def test_stats_experiment_observability_keeps_trigger_and_search_distributions(self) -> None:
        records = [
            {"kind": "memo_summary", "groups": 4, "group_expressions": 9},
            {"kind": "pipeline_summary", "bindings_built": 7},
            {
                "kind": "rule_summary",
                "rule_hash": "a",
                "binding_attempts": 3,
                "generated_alternatives": 1,
            },
            {
                "kind": "rule_candidate",
                "rule_hash": "a",
                "status": "applied_rbo",
                "match_us": 4,
                "constraint_us": 2,
                "instantiate_us": 3,
            },
            {
                "kind": "rule_candidate_outcome",
                "rule_hash": "a",
                "status": "memo_inserted",
                "memo_version_before": 5,
                "memo_version_after": 7,
            },
        ]
        observed = dsl_observability(records)
        aliases = [{"kind": "rule_summary", "rule_hash": "same", "rule_id": 1,
                    "binding_attempts": 3, "match_us": 4},
                   {"kind": "rule_summary", "rule_hash": "same", "rule_id": 2,
                    "binding_attempts": 5, "match_us": 8}]
        snapshots = aliases + [{**aliases[0], "binding_attempts": 7, "match_us": 9}]
        combined = dsl_observability(snapshots)["rules"]["same"]
        self.assertEqual(combined["binding_attempts"], 12)
        self.assertEqual(combined["match_us"], 17)
        self.assertEqual(combined["rule_ids"], [1, 2])
        self.assertNotIn("rule_id", combined)
        self.assertEqual(aliases[0]["binding_attempts"], 3)
        run = {
            "workload": "tpch",
            "query": "q01.sql",
            "modes": {},
            "rule_profile": None,
            "stats_experiments": [{
                "path": "/tmp/card.yaml",
                "modes": {"replacement": {
                    "plan_rc": 0,
                    "rows_rc": 0,
                    "optimizer": "pg_orca",
                    "stats_events": [{
                        "kind": "stats_injection",
                        "fingerprint": "f",
                        "native_rows": 10,
                        "rows": 20,
                    }],
                    "experiment_outcomes": [{
                        "experiment": "card-2x",
                        "memo_groups": 4,
                        "stats_targets": [{"selector_kind": "expression", "selector": "g",
                                           "operator": "CLogicalGet", "fingerprint": "g",
                                           "requested_rows": 30, "consumed": True}],
                    }],
                    "optimization_ms": 2,
                    "planning_ms": 3.0,
                    "execution_ms": 1.0,
                    "dsl_observability": observed,
                }},
            }],
        }

        observations = experiment_observations([run])
        distributions = experiment_distribution_summary(observations)
        summary = distributions["groups"][0]

        self.assertEqual(distribution([1, 2, 9])["p50"], 2)
        self.assertEqual(summary["statistics"]["f"]["scale"]["mean"], 2.0)
        self.assertEqual(summary["search_space"]["group_expressions"]["max"], 9)
        self.assertEqual(
            summary["rule_triggers"]["a"]["generated_alternatives"]["mean"],
            1.0,
        )
        self.assertEqual(
            summary["candidate_triggers"]["a"]["statuses"]["applied_rbo"]["max"],
            1,
        )
        self.assertEqual(
            summary["candidate_effects"]["a"]["memo_version_delta"]["max"],
            2,
        )
        point = distributions["factor_curves"][0]["points"][0]
        self.assertTrue(point["intervened"])
        self.assertEqual(point["scale"], 2.0)
        self.assertEqual(point["scale_basis"], "stats_at_application")
        self.assertEqual(point["intervention_targets"][0]["fingerprint"], "g")
        self.assertEqual(point["search"]["memo_groups"], 4)
        self.assertEqual(
            point["rule_triggers"],
            {"a": {"binding_attempts": 3, "generated_alternatives": 1}},
        )
        self.assertEqual(point["candidate_triggers"]["a"]["statuses"], {"applied_rbo": 1})

    def test_experiment_status_does_not_accept_failed_or_fallback_arms(self) -> None:
        success = {
            "plan_rc": 0, "rows_rc": 0, "optimizer": "pg_orca",
            "rows_hash": "same", "experiment_outcomes": [{"experiment": "card", "stats_targets": []}],
        }
        cases = [
            ({}, "ok"),
            ({"plan_rc": 124}, "plan_timeout"),
            ({"plan_rc": 3, "error": "ERROR: canceling statement due to statement timeout"}, "plan_timeout"),
            ({"rows_rc": 124}, "rows_timeout"),
            ({"plan_rc": 3}, "plan_error"),
            ({"rows_rc": 3}, "rows_error"),
            ({"server_failure": True}, "server_failure"),
            ({"optimizer": "postgres"}, "fallback"),
            ({"optimizer": None}, "unknown_optimizer"),
            ({"experiment_outcomes": []}, "incomplete_trace"),
            ({"experiment_outcomes": [{}, {}]}, "incomplete_trace"),
            ({"experiment_outcomes": [{"experiment": "legacy"}]}, "incomplete_trace"),
        ]
        for changes, expected in cases:
            with self.subTest(expected=expected, changes=changes):
                result = {**success, **changes}
                self.assertEqual(experiment_run_status(result, True), expected)
                self.assertEqual(
                    profile_comparability(success, result, True)["result_comparable"],
                    expected == "ok",
                )
        self.assertEqual(experiment_run_status({}, False), "unknown")
        self.assertTrue(profile_comparability(
            success, {**success, "experiment_outcomes": []}, False,
        )["result_comparable"])
        self.assertEqual(profile_comparability(
            success, {**success, "rows_hash": "different"}, True,
        )["exclusions"], ["rows_mismatch"])
        self.assertFalse(profile_comparability(
            {**success, "plan_rc": 3}, {**success, "plan_rc": 3}, True,
        )["result_comparable"])

    def test_profile_exports_baseline_and_failed_samples_without_zero_filling(self) -> None:
        success = {
            "plan_rc": 0, "rows_rc": 0, "optimizer": "pg_orca", "rows_hash": "same",
            "stats_events": [{"kind": "stats_injection", "fingerprint": "f",
                              "native_rows": 10, "rows": 20}],
            "experiment_outcomes": [{"experiment": "card", "memo_groups": 4, "stats_targets": []}],
            "optimization_ms": 2, "planning_ms": 3, "execution_ms": 1,
            "dsl_observability": dsl_observability([
                {"kind": "rule_summary", "rule_hash": "a", "binding_attempts": 3},
            ]),
        }
        baseline = {**success, "experiment_outcomes": [], "stats_events": []}
        timeout = {**success, "plan_rc": 124, "rows_rc": 124,
                   "experiment_outcomes": [], "dsl_observability": dsl_observability([])}
        run = {
            "workload": "tpch", "query": "q04.sql", "stats_experiments": [],
            "rule_profile": {"rule_hash": "target", "scenarios": [
                {"stats_experiment": None, "arms": dict.fromkeys(("off", "rbo", "cbo"), baseline)},
                {"stats_experiment": "/tmp/card.yaml", "arms": {
                    "off": success, "rbo": timeout,
                    "cbo": {**success, "optimizer": "postgres", "experiment_outcomes": []},
                }},
                {"stats_experiment": "/tmp/card.yaml", "arms": dict.fromkeys(("off", "rbo", "cbo"), success)},
            ]},
        }
        observations = experiment_observations([run])
        self.assertEqual(len(observations), 9)
        self.assertEqual([x["status"] for x in observations[:3]], ["ok"] * 3)
        self.assertEqual(observations[4]["status"], "plan_timeout")
        self.assertEqual(observations[5]["status"], "fallback")
        self.assertFalse(observations[4]["comparison"]["result_comparable"])
        self.assertEqual(observations[4]["stats"], success["stats_events"])
        summary = experiment_distribution_summary(observations)
        group = next(g for g in summary["groups"]
                     if g["experiment_path"] and g["arm"] == "rbo")
        self.assertEqual(group["runs"], 2)
        self.assertEqual(group["complete_runs"], 1)
        self.assertEqual(group["result_comparable_runs"], 1)
        self.assertEqual(group["status_counts"], {"ok": 1, "plan_timeout": 1})
        self.assertEqual(group["experiment"], "card")
        self.assertEqual(group["profile_rule_hash"], "target")
        self.assertEqual(group["rule_triggers"]["a"]["binding_attempts"]["mean"], 3)
        self.assertEqual(group["search_space"]["memo_groups"]["count"], 1)
        curve = next(c for c in summary["factor_curves"] if c["arm"] == "rbo")
        self.assertEqual([p["complete"] for p in curve["points"]], [False, True])

        # A shared trace anchor is not a shared intervention: never pool bundles.
        run["rule_profile"]["intervention_rule_hashes"] = ["target", "companion"]
        bundled = experiment_observations([run])
        self.assertTrue(all(o["intervention_rule_hashes"] == ["target", "companion"] for o in bundled))
        combined = experiment_distribution_summary(observations + bundled)
        for field in ("groups", "factor_curves"):
            self.assertEqual(len(combined[field]), 2 * len(summary[field]))
            self.assertEqual(sum(g.get("intervention_rule_hashes") == ["companion", "target"]
                                 for g in combined[field]), len(summary[field]))

    def test_profile_requires_consumed_and_matching_stats_targets(self) -> None:
        target = {"selector_kind": "expression", "selector": "f", "operator": "CLogicalGet",
                  "fingerprint": "f", "requested_rows": 10, "consumed": True}

        def result(targets):
            return {"plan_rc": 0, "rows_rc": 0, "optimizer": "pg_orca", "rows_hash": "same",
                    "experiment_outcomes": [{"experiment": "card", "stats_targets": targets}],
                    "stats_events": [{"kind": "stats_injection", "changed": False}]}

        reference = result([target])
        self.assertTrue(profile_comparability(reference, reference, True)["result_comparable"])
        self.assertEqual(experiment_run_status(result([{**target, "consumed": False}]), True),
                         "injection_unconsumed")
        self.assertFalse(profile_comparability(
            reference, result([{**target, "consumed": False}]), True,
        )["result_comparable"])
        self.assertEqual(experiment_run_status(result([{}]), True), "incomplete_trace")
        for field, value in (("selector", "g"), ("fingerprint", "g"), ("requested_rows", 20),
                             ("operator", "CLogicalSelect"), ("selector_kind", "relations")):
            with self.subTest(field=field):
                self.assertEqual(profile_comparability(
                    reference, result([{**target, field: value}]), True,
                )["exclusions"], ["injection_target_mismatch"])
        second = {**target, "selector": "g", "fingerprint": "g"}
        self.assertTrue(profile_comparability(
            result([target, second]), result([second, target]), True,
        )["result_comparable"])

    def test_workload_rule_profile_changes_only_target_policy(self) -> None:
        args = SimpleNamespace(
            profile_rule="0123456789abcdef",
            profile_rbo_phase="pre_join",
            profile_effect="preserves_join_graph",
        )
        with tempfile.TemporaryDirectory() as temporary:
            policies = write_profile_policies(Path(temporary), args)
            off = policies["off"].read_text(encoding="utf-8")
            rbo = policies["rbo"].read_text(encoding="utf-8")
            cbo = policies["cbo"].read_text(encoding="utf-8")
            args.profile_cbo_only = True
            binary_dir = Path(temporary) / "binary"
            binary_dir.mkdir()
            binary = write_profile_policies(binary_dir, args)
            self.assertEqual(set(binary), {"off", "cbo"})
            self.assertFalse((binary_dir / "profile-rbo.policy").exists())
            self.assertEqual(binary["off"].read_text(), off)
            self.assertEqual(binary["cbo"].read_text(), cbo)

        self.assertIn("- rule: 0123456789abcdef\n", off)
        self.assertIn("enabled: false", off)
        self.assertIn("placement: rbo", rbo)
        self.assertIn("phase: pre_join", rbo)
        self.assertIn("placement: cbo", cbo)

    def test_cbo_bundle_policy_toggles_every_declared_rule_and_rejects_duplicates(self):
        with self.assertRaisesRegex(ValueError, "joint rule bundle"):
            cbo_contribution({}, {"rule_profile": {
                "intervention_rule_hashes": ["aaaaaaaaaaaaaaaa", "bbbbbbbbbbbbbbbb"]}}, Path("/tmp"))
        from ml_orca.collect.run_workload_comparison import profile_targets
        args = SimpleNamespace(profile_rule='a'*16, profile_companion_rule=['C'*16, 'b'*16],
                               profile_cbo_only=True, profile_rbo_phase='pre_join',
                               profile_effect='preserves_join_graph')
        self.assertEqual(profile_targets(args), ['a'*16, 'b'*16, 'c'*16])
        with tempfile.TemporaryDirectory() as directory:
            policies = write_profile_policies(Path(directory), args)
            self.assertEqual(tuple(policies), ('off', 'cbo'))
            for arm, enabled in (('off', 'false'), ('cbo', 'true')):
                text = policies[arm].read_text()
                self.assertEqual(text.count('enabled: ' + enabled), 3)
                for target in profile_targets(args):
                    self.assertEqual(text.count('- rule: ' + target), 1)
            original = policies['off'].read_text()
            args.profile_companion_rule = ['A'*16]
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                write_profile_policies(Path(directory), args)
            self.assertEqual(policies['off'].read_text(), original)
        for companions, cbo in ((['bad'], True), (['b'*16], False)):
            args.profile_companion_rule, args.profile_cbo_only = companions, cbo
            with self.assertRaises(ValueError):
                profile_targets(args)

    def test_production_rules_share_source_symbols_and_bind_target_aliases(self) -> None:
        import re

        legacy_equality = re.compile(
            r'\b(?:Table|Attrs|Predicate|Schema|ExprList|Func|Order|Frame|Window|Scalar)Eq\(')
        for number, line in enumerate(
                (SCRIPT_DIR / 'rules/orca_replacements.rules').read_text().splitlines(), 1):
            if line and not line.startswith('#'):
                self.assertNotRegex(line, legacy_equality, f'legacy equality on line {number}')

    def test_syntax_migrations_preserve_the_complete_legacy_rule(self) -> None:
        import hashlib
        import re

        def expand_guards(line):
            return re.sub(r'\b(ErrorFree|Deterministic)\(([a-z]\d+(?:,[a-z]\d+)+)\)',
                          lambda m: ';'.join(f'{m[1]}({x})' for x in m[2].split(',')), line)

        def expand_reads(source, clauses):
            # Reconstruct the two original reads independently of the parser.
            # A scope must resolve to exactly one source slot pair in this corpus.
            expanded = []
            for clause in clauses.split(';'):
                if clause.startswith('AttrsUnion(s'):
                    clause = clause.replace('AttrsUnion', 'SchemaUnion', 1)
                scope = re.fullmatch(r'AttrsSub\((p\d+),([ast]\d+),([ast]\d+)\)', clause)
                if not scope:
                    expanded.append(clause)
                    continue
                predicate, left, right = scope.groups()
                self.assertEqual(len(re.findall(rf'\b{predicate}\b', source)), 1)
                reads = re.findall(rf'\b{predicate} (a\d+) (a\d+)\b', source)
                self.assertEqual(len(reads), 1)
                a, b = reads[0]
                expanded.extend((f'AttrsSub({a},{left})', f'AttrsSub({b},{right})'))
            return expanded

        def restore_references(line, offset):
            # Historical digests include alias names and the position of the binding block.
            source, target, clauses = line.split('|')
            symbol = re.compile(r'\b[a-z]\d+\b')
            captured = set(symbol.findall(source))
            reserved = set(symbol.findall(line))
            # Shared arms had separate slots for each occurrence of a predicate or column.
            bindings = []

            def fresh(name):
                alias = next(f'{name[0]}{i}' for i in range(len(reserved) + 1)
                             if f'{name[0]}{i}' not in reserved)
                reserved.add(alias)
                return alias

            # Historical set operations gave the first input its own slot
            # even when its ordered columns were also the output vector.
            ports = re.findall(r'((?:Union|Intersect|Except)\*?)<(a\d+) \2 ', target)
            for op, output in ports:
                if output in captured:
                    continue
                alias = fresh(output)
                target = target.replace(f'{op}<{output} {output} ', f'{op}<{output} {alias} ', 1)
                clauses, count = re.subn(
                    rf'(?:OutputAttrs|AttrsUnion|AttrsIntersect)\({output},[^)]+\)',
                    lambda m: f'{m[0]};{alias} := {output}', clauses)
                self.assertEqual(count, 1)

            def restore(match):
                name = match[0]
                if name not in captured:
                    return name
                alias = fresh(name)
                bindings.append(f'{alias} := {name}')
                return alias

            target = symbol.sub(restore, target)
            bindings.sort(key=lambda b: (b[0] != 't', b[0] != 'p'))
            parts = clauses.split(';') if clauses else []
            self.assertLessEqual(offset, len(parts))
            parts[offset:offset] = bindings
            return source, target, ';'.join(parts)

        kinds = {'t': 'Table', 'p': 'Predicate', 'a': 'Attrs',
                 's': 'Schema', 'e': 'ExprList', 'f': 'Func',
                 'o': 'Order', 'm': 'Frame', 'w': 'Window'}
        pending = None
        suffix = None
        checked = 0
        revised = None
        for line in (SCRIPT_DIR / 'rules/orca_replacements.rules').read_text().splitlines():
            if line and not line.startswith('#'):
                line = expand_guards(line)
            if line.startswith('# REVISED_TARGET '):
                self.assertIsNone(pending)
                self.assertIsNone(revised)
                revised = re.fullmatch(r'# REVISED_TARGET legacy_hash=[0-9a-f]{16}; preserved_guards=(\d+); '
                                       r'source_guards_sha256=([0-9a-f]{64})', line)
                self.assertIsNotNone(revised)
            elif revised is not None and line and not line.startswith('#'):
                source, _, clauses = line.split('|')
                count, digest = revised.groups()
                prefix = clauses.split(';')[:int(count)]
                self.assertEqual(len(prefix), int(count))
                self.assertEqual(hashlib.sha256((source + '|' + ';'.join(prefix)).encode('ascii')).hexdigest(), digest)
                checked += 1
                revised = None
            elif line.startswith('# APPENDED source_sha256='):
                self.assertIsNone(pending)
                match = re.fullmatch(
                    r'# APPENDED source_sha256=([0-9a-f]{64}); legacy_hash=[0-9a-f]{16}; added: (.+)', line)
                self.assertIsNotNone(match)
                pending, suffix = match.groups()
            elif line and not line.startswith('#') and suffix is not None:
                self.assertTrue(line.endswith(';' + suffix))
                source, target, clauses = line.removesuffix(';' + suffix).split('|')
                previous = '|'.join((source, target, ';'.join(expand_reads(source, clauses))))
                self.assertEqual(hashlib.sha256(previous.encode('ascii')).hexdigest(), pending)
                self.assertTrue(set(previous.split('|')[2].split(';')).isdisjoint(suffix.split(';')))
                pending = suffix = None
                checked += 1
            elif line.startswith(('# SYNTAX_ONLY legacy_hash=', '# PARTIAL_BINDING legacy_hash=',
                                '# FORMALSQL_PROVED legacy_hash=', '# SOURCE_CONDITIONAL legacy_hash=',
                                '# STRENGTHENED legacy_hash=')):
                self.assertIsNone(pending)
                added = []
                if line.startswith('# STRENGTHENED'):
                    added = line.split('; added: ', 1)[1].split()
                    self.assertTrue(added)
                elif line.startswith(('# FORMALSQL_PROVED', '# SOURCE_CONDITIONAL')):
                    self.assertRegex(
                        line,
                        r'FormalSQL/Rocq (?:OUTCOME_EQ|BAG_OUTCOME_EQ|BAG_EQ|PROJECTED_BAG_EQ|ORDERED_EQ): kernel-checked')
                else:
                    self.assertIn('native expression proof: UNKNOWN', line)
                pending = re.search(r'legacy_hash=([0-9a-f]{16});', line).group(1)
                position = re.search(r'; bindings_after=(\d+);', line)
                offset = int(position[1]) if position else 0
            elif line and not line.startswith('#') and pending:
                source, target, clauses = restore_references(line, offset)
                # The historical corpus names each projected schema immediately
                # after the column definition. Preserve that order in the digest.
                reserved = set(re.findall(r'\bs\d+\b', line))
                compact = r'(Proj\*?|(?:Union|Intersect|Except)\*?)<(a\d+)((?: a\d+ a\d+)?)>'
                for op, attrs, ports in re.findall(compact, target):
                    self.assertEqual(bool(ports), not op.startswith("Proj"))
                    schema = next(f's{i}' for i in range(len(reserved) + 1)
                                  if f's{i}' not in reserved)
                    reserved.add(schema)
                    target = target.replace(f'{op}<{attrs}{ports}>', f'{op}<{attrs} {schema}{ports}>', 1)
                    clauses, count = re.subn(
                        rf'(?:OutputAttrs|AttrsUnion|AttrsIntersect)\({attrs},[^)]+\)',
                        lambda m: f'{m[0]};SchemaFromAttrs({schema},{attrs})', clauses)
                    self.assertEqual(count, 1)
                captured = set(re.findall(r'\b[a-z]\d+\b', source))
                defined = set()
                legacy = []
                # Typed ANY/ALL decomposition is the canonical spelling of the
                # old PredicateAny/All bridge.  Keep this identity check
                # structural: the target quantifier supplies the output
                # predicate/attrs/table, while the binding carries the source
                # predicate and ordered comparison arguments.
                quantifier = re.fullmatch(
                    r'(Any|All)<(p\d+) (a\d+)>\(Input<(t\d+)>,Input<(t\d+)>\)', target)
                source_filter = re.fullmatch(
                    r'Filter<(p\d+) [^>]+>\(Input<(t\d+)>\)', source)
                quantified_outputs = set()
                if quantifier and source_filter:
                    quantified_kind, target_predicate, target_attrs, _, target_table = quantifier.groups()
                    source_predicate, _ = source_filter.groups()
                nulls = dict(re.findall(r'(e\d+) := ExprNulls\((a\d+)\)', clauses))
                list_outputs = dict((expr, attrs) for attrs, expr in
                                    re.findall(r'OutputAttrs\((a\d+),(e\d+)\)', clauses))
                remaining = expand_reads(source, clauses)
                for guard in added:
                    self.assertEqual(remaining.count(guard), 1, guard)
                    remaining.remove(guard)
                for clause in remaining:
                    if ':=' not in clause:
                        output = re.fullmatch(r'OutputAttrs\((a\d+),(e\d+)\)', clause)
                        if output and output[2] in nulls:
                            self.assertIn(output[2], defined)
                            defined.add(output[1])
                            continue  # Reassembled into the legacy multi-output constructor below.
                        legacy.append(clause)
                        output = re.fullmatch(r'OutputAttrs\((a\d+),(t\d+)\)', clause)
                        if output:
                            self.assertIn(output[2], captured | defined)
                            defined.add(output[1])
                        metadata = re.fullmatch(r'(?:AttrsUnion|SchemaFromAttrs)\(([as]\d+),.*\)', clause)
                        if metadata:
                            defined.add(metadata[1])
                        continue
                    quantified = re.fullmatch(r'(Any|All)\(([^()]*)\) := (p\d+)', clause)
                    if quantified:
                        kind, _, carrier = quantified.groups()
                        self.assertIsNotNone(quantifier, 'typed quantifier needs a quantified target')
                        self.assertIsNotNone(source_filter, 'typed quantifier needs a source filter')
                        self.assertEqual(kind, quantified_kind)
                        self.assertEqual(carrier, source_predicate)
                        legacy.append(
                            f'Predicate{kind}({source_predicate},{target_predicate},'
                            f'{target_attrs},{target_table})')
                        quantified_outputs.update((target_predicate, target_attrs, target_table))
                        continue
                    comparison = re.fullmatch(r'(p\d+) := Compare\(([^()]*)\)', clause)
                    if comparison and comparison.group(1) in quantified_outputs:
                        continue
                    null_constructor = re.fullmatch(r'(e\d+) := ExprNulls\((a\d+)\)', clause)
                    if null_constructor:
                        expr, template = null_constructor.groups()
                        self.assertNotIn(expr, captured | defined)
                        self.assertIn(template, captured | defined)
                        self.assertIn(expr, list_outputs)
                        defined.add(expr)
                        legacy.append(f'ExprNulls({expr},{template},{list_outputs[expr]})')
                        continue
                    # Typed expression decomposition keeps the source carrier on
                    # the right of ':='; its legacy constraint put that carrier
                    # back in the first position.  Keep the identity check on
                    # the same operator/operand graph without special-casing a
                    # particular subquery kind.
                    decomposition = re.fullmatch(
                        r'(ExprList(?:ScalarSubquery|Exists|NotExists|Any|All))\(([^()]*)\) := ([a-z]\d+)',
                        clause)
                    if decomposition:
                        kind, operands, carrier = decomposition.groups()
                        self.assertIn(carrier, captured | defined)
                        legacy.append(f'{kind}({carrier},{operands})')
                        continue
                    construction = re.fullmatch(
                        r'([a-z]\d+) := (ExprConcat|ExprList(?:ScalarSubquery|Exists|NotExists|Any|All))\(([^()]*)\)',
                        clause)
                    if construction:
                        output, kind, operands = construction.groups()
                        self.assertNotIn(output, captured | defined)
                        defined.add(output)
                        legacy.append(f'{kind}({output},{operands})')
                        continue
                    # The existing positional constructor has identical arguments
                    # in both spellings; it is not a new semantic premise.
                    constructor = re.fullmatch(r'(p\d+) := (NullSafeEq|And)\(([ap]\d+),([ap]\d+)\)', clause)
                    if constructor:
                        lhs, kind, left, right = constructor.groups()
                        self.assertNotIn(lhs, captured | defined)
                        self.assertEqual(left[0], 'a' if kind == 'NullSafeEq' else 'p')
                        self.assertEqual(right[0], left[0])
                        defined.add(lhs)
                        legacy.append(f'Predicate{kind}({lhs},{left},{right})')
                        continue
                    not_true = re.fullmatch(r'(p\d+) := NotTrue\((p\d+)\)', clause)
                    if not_true:
                        lhs, rhs = not_true.groups()
                        self.assertNotIn(lhs, captured | defined)
                        self.assertIn(rhs, captured | defined)
                        defined.add(lhs)
                        legacy.append(f'PredicateNotTrue({lhs},{rhs})')
                        continue
                    ref = re.fullmatch(r'([a-z]\d+) := ([a-z]\d+)', clause)
                    self.assertIsNotNone(ref, 'syntax migration must retain the legacy definition')
                    lhs, rhs = ref.groups()
                    if lhs in quantified_outputs:
                        continue
                    self.assertNotIn(lhs, captured | defined)
                    self.assertIn(rhs, captured | defined)
                    self.assertEqual(lhs[0], rhs[0])
                    defined.add(lhs)
                    legacy.append(f'{kinds[lhs[0]]}Eq({lhs},{rhs})')
                self.assertTrue(defined)
                identity = 0xcbf29ce484222325
                for byte in '|'.join((source, target, ';'.join(legacy))).encode('ascii'):
                    identity = ((identity ^ byte) * 0x100000001b3) & ((1 << 64) - 1)
                self.assertEqual(f'{identity:016x}', pending, 'operator tree or premises changed')
                pending = None
                checked += 1
        self.assertIsNone(pending)
        self.assertIsNone(revised)
        self.assertGreater(checked, 0)

    def test_extraction_derives_residual_dependencies(self) -> None:
        import re

        observations = set()
        for line in (SCRIPT_DIR / 'rules/orca_replacements.rules').read_text().splitlines():
            if not line.startswith(('Compute<', 'Filter<')):
                continue
            source, target, clauses = line.split('|')
            if '(Bind<' not in target:
                continue
            owner, source_list = re.match(r'(Compute|Filter)<([ep]\d+) ', source).groups()
            residual = re.match(r'(?:Compute|Filter)<([ep]\d+) ScalarDeps\(\1\)[ >]', target)
            self.assertIsNotNone(residual, target)
            self.assertNotEqual(source_list, residual[1])
            self.assertNotIn('ExprList', clauses)
            selected = re.search(r'Bind<n\d+ (a\d+)>', target)[1]
            outputs = re.search(r'OutputAttrs\((a\d+),t\d+\)', clauses)[1]
            self.assertIn(f'DepsDisjoint({source_list},{selected})', clauses.split(';'))
            self.assertIn(f'DepsDisjoint({outputs},{selected})', clauses.split(';'))
            quantified = re.search(r';(Any|All)\(', clauses)
            kind = (quantified[1] if quantified else
                    ('NotExists' if 'Not(' in clauses else 'Exists') if 'Exists(' in clauses else 'ScalarSubquery')
            observations.add((owner, kind))
        self.assertEqual(observations, {(owner, kind) for owner in ('Compute', 'Filter')
                                      for kind in ('ScalarSubquery', 'Exists', 'NotExists', 'Any', 'All')})

    def test_scalar_extraction_retires_the_legacy_shortcuts(self) -> None:
        rule_files = [SCRIPT_DIR / 'rules/orca_replacements.rules',
                      *sorted((SCRIPT_DIR / 'e2e/suites').glob('*/rules'))]
        for path in rule_files:
            rules = [line for line in path.read_text().splitlines()
                     if line.strip() and not line.lstrip().startswith('#')]
            for shortcut in ('PredicateScalarSubquery(', 'ExprListScalarSubquery(',
                             'ExprListExists(', 'ExprListNotExists(', 'ExprListAny(', 'ExprListAll('):
                with self.subTest(path=path, shortcut=shortcut):
                    self.assertFalse(any(shortcut in line for line in rules))

    def test_replacement_rule_identities_are_explicitly_classified(self) -> None:
        rule_file = SCRIPT_DIR / "rules" / "orca_replacements.rules"
        identities, errors = audit_rule_file(rule_file)

        self.assertEqual(errors, [])
        self.assertEqual(
            sum(item.classification.startswith("BRIDGE(") for item in identities),
            0,
        )
        self.assertEqual(
            sorted(item.classification for item in identities),
            ["DIRECT(expression-rewrite)"] * 4 + ["DIRECT(metadata-property)"] * 2
            + ["DIRECT(predicate-order)"],
        )

    def test_replacement_rule_identity_requires_an_immediate_tag(self) -> None:
        rule = "Input<t0>|Input<t1>|TableEq(t1,t0)\n"
        _, errors = audit_rule_text(rule)

        self.assertRegex(errors[0], "requires exactly one immediate")

    def test_replacement_inventory_merges_runtime_and_causal_evidence(self) -> None:
        runtime = {
            "xforms": [
                {"name": "CXformSimplifyGbAgg", "category": "semantic_rewrite"},
                {
                    "name": "CXformJoinAssociativity",
                    "category": "join_enumeration",
                    "replacement_owner": "dphyper",
                },
                {
                    "name": "CXformImplementFullOuterMergeJoin",
                    "category": "implementation_property",
                },
            ]
        }
        matrices = [
            {
                "case": "simplify",
                "xforms": ["CXformSimplifyGbAgg"],
                "scope": "key-backed pure dedup",
                "status": "verified_partial_replacement",
                "dsl_rules": [101],
                "dsl_rule_hashes": ["0123456789abcdef"],
                "excluded_native_domains": ["unsafe error reordering"],
            }
        ]

        inventory = merge_inventory(runtime, matrices)
        graph = {'nodes': [{'rule_hash': '0123456789abcdef'}]}
        self.assertEqual(merge_inventory(runtime, matrices, graph), inventory)
        with self.assertRaisesRegex(ValueError, 'simplify:.*absent rules'):
            merge_inventory(runtime, matrices, {'nodes': []})

        self.assertEqual(inventory["summary"]["verified_partial_xforms"], 1)
        self.assertEqual(
            inventory["xforms"][0]["replacement_status"],
            "verified_partial_replacement",
        )
        self.assertEqual(
            inventory["xforms"][0]["evidence"][0]["dsl_rule_hashes"],
            ["0123456789abcdef"],
        )
        self.assertEqual(
            inventory["xforms"][0]["evidence"][0]["excluded_native_domains"],
            ["unsafe error reordering"],
        )
        self.assertEqual(
            inventory["xforms"][1]["replacement_status"],
            "replaced_by_dphyper",
        )
        self.assertEqual(
            inventory["xforms"][2]["replacement_status"],
            "retained_in_cascades",
        )

    def test_provenance_audit_separates_retained_and_native_logic(self) -> None:
        runtime = {
            "xforms": [
                {"name": "CXformRewrite", "category": "semantic_rewrite"},
                {"name": "CXformSplit", "category": "implementation_property"},
            ]
        }
        records = [
            {"kind": "memo_alternative", "source": "input", "origin": "input"},
            {
                "kind": "memo_alternative",
                "source": "dsl",
                "origin": "CXformDSLRule_Select",
            },
            {
                "kind": "memo_alternative",
                "source": "native",
                "origin": "CXformSplit",
            },
            {
                "kind": "memo_alternative",
                "source": "native",
                "origin": "CXformRewrite",
            },
        ]

        audit = audit_memo_provenance(runtime, records)

        self.assertEqual(audit["origin_categories"]["retained_cascades"], 1)
        self.assertEqual(audit["unexpected_native_origins"], {"CXformRewrite": 1})

    def test_replacement_matrix_requires_causal_four_states(self) -> None:
        targets = ["CXformSimplifyGbAgg", "CXformCollapseGbAgg"]
        matrix = {
            "replacement": {"xforms": targets},
            "plans": [
                {"name": "native", "dsl": False},
                {"name": "shadow"},
                {
                    "name": "negative",
                    "dsl": False,
                    "disable_xforms": targets,
                },
                {
                    "name": "replacement",
                    "disable_xforms": targets,
                    "provenance": {
                        "required_sources": ["dsl"],
                        "forbidden_origins": targets,
                    },
                },
            ],
            "rows": {"disable_xforms": targets},
        }

        self.assertIsNone(validate_replacement_matrix(matrix))
        for plan in matrix["plans"][:2]:
            with self.subTest(state=plan["name"]):
                plan["disable_xforms"] = targets[:1]
                with self.assertRaisesRegex(ValueError, "must enable every target"):
                    validate_replacement_matrix(matrix)
                del plan["disable_xforms"]
        matrix["replacement"]["excluded_native_domains"] = [""]
        with self.assertRaisesRegex(ValueError, "unique descriptions"):
            validate_replacement_matrix(matrix)
        del matrix["replacement"]["excluded_native_domains"]
        del matrix["plans"][3]["provenance"]
        with self.assertRaisesRegex(ValueError, "must require memo provenance"):
            validate_replacement_matrix(matrix)

    def test_replacement_matrix_rejects_noncausal_controls(self) -> None:
        matrix = {
            "replacement": {"xforms": ["CXformSimplifyGbAgg"]},
            "plans": [
                {"name": "native", "dsl": False},
                {"name": "shadow"},
                {"name": "negative", "dsl": False},
                {
                    "name": "replacement",
                    "disable_xforms": ["CXformSimplifyGbAgg"],
                },
            ],
            "rows": {"disable_xforms": ["CXformSimplifyGbAgg"]},
        }

        with self.assertRaisesRegex(ValueError, "negative must disable"):
            validate_replacement_matrix(matrix)

    def test_e2e_can_preserve_extension_guc_defaults(self) -> None:
        self.assertEqual(
            bool_guc_setting("pg_orca.enable_dphyper", "default", False),
            "RESET pg_orca.enable_dphyper;",
        )

    def test_replacement_requires_every_declared_application_in_an_orca_plan(self) -> None:
        plan = {"name": "replacement"}
        hashes = ["0123456789abcdef", "fedcba9876543210"]
        trace = "Optimizer: pg_orca\n"
        for rule in hashes:
            trace += "DSL_TRACE " + json.dumps(
                {"kind": "application", "status": "applied", "rule_hash": rule}) + "\n"
        self.assertEqual(actual_plan(plan, trace, required_hashes=hashes), plan)
        with self.assertRaisesRegex(ValueError, hashes[0]):
            actual_plan(plan, trace.replace("applied", "match_rejected", 1), required_hashes=hashes)
        with self.assertRaisesRegex(ValueError, "ORCA plan"):
            actual_plan(plan, trace + "Falling back to Postgres", required_hashes=hashes)

    def test_e2e_alternative_matching_rejects_xform_name_prefixes(self) -> None:
        output = (
            'TRACE,"Xform: CXformPushGbBelowUnionAll\n'
            "Input:\nAlternatives:\n0:\n"
            'TRACE,"Xform: CXformPushGbBelowUnion\n'
            "Input:\nAlternatives:\n"
        )

        self.assertTrue(
            produced_alternative(output, "CXformPushGbBelowUnionAll")
        )
        self.assertFalse(
            produced_alternative(output, "CXformPushGbBelowUnion")
        )

    def test_native_tree_belongs_to_one_output_alternative(self):
        trace = ('TRACE,"Xform: CXformDemo\nInput:\n+--CLogicalProject\nAlternatives:\n'
                 '0: \n+--CLogicalSelect\n   +--CLogicalGet "a"\n'
                 '1: \n+--CLogicalGbAgg( Global )\n   +--CLogicalGet "b"\n",\n')
        match = {"xform": "CXformDemo", "tree": ["+--CLogicalGbAgg", "   +--CLogicalGet"]}
        self.assertTrue(produced_alternative(trace, match))
        self.assertFalse(produced_alternative(trace, dict(match, xform="CXformOther")))
        for tree in (["+--CLogicalProject"], ["+--CLogicalSelect"],
                     ["+--CLogicalSelect", "   +--CLogicalGet", *match["tree"]]):
            self.assertFalse(produced_alternative(trace, dict(match, tree=tree)))
        with self.assertRaises(ValueError):
            produced_alternative(trace, dict(match, tree=[]))

    def test_subset_tree_needs_one_matching_native_and_dsl_alternative(self):
        from run_e2e_cases import matching_subset_trees

        root = "CLogicalInnerJoin"
        tree = ["+--" + root, "   |--CLogicalSelect", "   +--CLogicalGet"]
        native = {"xform": "CXformDemo", "tree": tree}
        dsl = {"xform": "CXformDSLRule_Select", "tree": tree}
        case = {"replacement": {"xforms": ["CXformDemo"]},
                "plans": [{"name": "native", "alternative": [native]}],
                "rule_subset_check": {"require_matching_tree": True}}

        def match(*alts):
            return matching_subset_trees(case, {"alternative": list(alts)}, {root: []})

        self.assertEqual(match(dsl), {root: dsl})
        for alts in ([native], [dsl, dsl], [dict(dsl, tree=tree[:1])]):
            with self.subTest(alts=alts), self.assertRaises(ValueError):
                match(*alts)

    def test_subset_requires_matching_tree_even_when_join_is_in_memo(self):
        from run_e2e_cases import minimal_rule_sets

        rule = "0123456789abcdef"
        root = "CLogicalInnerJoin"
        tree = ["+--" + root, "   |--CLogicalSelect", "   +--CLogicalGet"]
        plans = [{"name": name, "disable_xforms": [], "alternative": [{"xform": xform, "tree": tree}]}
                 for name, xform in (("native", "CXformDemo"), ("replacement", "CXformDSLRule_Select"))]
        case = {"plans": plans, "replacement": {"xforms": ["CXformDemo"]}, "rows": {},
                "rule_subset_check": {"candidates": [rule], "minimal_for_operator": {root: [[rule]]},
                                      "require_matching_tree": True}}
        trace = ('Optimizer: pg_orca\n'
                 'DSL_TRACE {"kind":"memo_alternative","stage":0,"group":1,"group_expression":0,'
                 '"source":"dsl","operator":"CLogicalInnerJoin"}\n'
                 'DSL_TRACE {"kind":"memo_provenance_summary","stage":0,"input":0,"dsl":1,'
                 '"dphyper":0,"dsl_dphyper":0,"native":0}\n'
                 'TRACE,"Xform: CXformDSLRule_Select\nInput:\n+--CLogicalSelect\nAlternatives:\n0: \n'
                 + "\n".join(tree) + '\n",\n')
        wrong = trace.replace("|--CLogicalSelect", "|--CLogicalGet")
        with tempfile.TemporaryDirectory() as directory, \
                patch("run_e2e_cases.run_plan", side_effect=[wrong, trace]), \
                patch("run_e2e_cases.run_orca_rows", return_value="1\n"):
            args = SimpleNamespace(artifact_dir=directory, disable_xform=[])
            actual = minimal_rule_sets(args, "SELECT 1", case, ["1"], Path(directory) / "subsets.json")
        self.assertEqual(actual, case["rule_subset_check"])

    def test_subset_check_requires_complete_memo(self):
        from run_e2e_cases import memo_operators

        row = 'DSL_TRACE {"kind":"memo_alternative","stage":0,"group":1,"group_expression":0,"source":"dsl","operator":"CLogicalGet"}'
        summary = 'DSL_TRACE {"kind":"memo_provenance_summary","stage":0,"input":0,"dsl":1,"dphyper":0,"dsl_dphyper":0,"native":0}'
        self.assertEqual(memo_operators(row + "\n" + summary), {"CLogicalGet"})
        for trace in (row, summary, row + "\n" + row + "\n" + summary,
                      row + "\n" + summary.replace('"dsl":1', '"dsl":2')):
            with self.subTest(trace=trace), self.assertRaises(ValueError):
                memo_operators(trace)

    def test_e2e_audits_transitive_memo_provenance(self) -> None:
        output = (
            'TRACE,"DSL_TRACE {"kind":"memo_alternative","source":"input",'
            '"origin":"input"}\n'
            'TRACE,"DSL_TRACE {"kind":"memo_alternative","source":"dsl",'
            '"origin":"CXformSelect2Filter"}\n'
        )
        contract = {
            "required_sources": ["dsl"],
            "required_origins": ["CXformSelect2Filter"],
            "forbidden_origins": ["CXformSelect2Apply"],
        }

        self.assertEqual(len(memo_provenance(output)), 2)
        self.assertEqual(
            actual_plan({"provenance": contract}, output)["provenance"], contract
        )

    def test_e2e_rule_edges_accept_versioned_batches(self) -> None:
        edge = {"scheduler": "cbo", "src_rule": "src", "dst_rule": "dst",
                "target_path": "r"}
        expected = {"rule_edges": [edge]}
        for event in (
            {"kind": "rule_edge", **edge},
            {"kind": "rule_edge_batch", "engine": "pgorca", "scheduler": "cbo", "schema_version": 2,
             "edges": [["src", "dst", "r", "r", "ready_cbo", 0, 0, 1, 5, 2,
                        "memo_consumes", "memo_inserted"]]},
        ):
            with self.subTest(kind=event["kind"]):
                output = "DSL_TRACE " + json.dumps(event)
                self.assertEqual(actual_plan(expected, output), expected)
                wrong = {"rule_edges": [{**edge, "target_path": "r.0"}]}
                self.assertEqual(actual_plan(wrong, output), {"rule_edges": []})

    def test_dphyper_stability_preserves_imported_statement_ids(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            cases = Path(directory) / "cases.sql"
            cases.write_text("SELECT 1\n\nSELECT 3\n", encoding="utf-8")

            self.assertEqual(
                imported_cases("app", cases),
                [("app:1", "SELECT 1"), ("app:3", "SELECT 3")],
            )

    def test_dphyper_stability_parses_region_events(self) -> None:
        events = parse_dphyper_events(
            'TRACE,"DPHyper: status=applied group=4 nodes=5 '
            'enumeration=simplified mode=replacement",\n'
            'TRACE,"DPHyper: status=fallback reason=pair_budget '
            'owner=greedy_nary",\n'
        )

        self.assertEqual(
            events,
            [
                {
                    "status": "applied",
                    "group": 4,
                    "nodes": 5,
                    "enumeration": "simplified",
                    "mode": "replacement",
                },
                {
                    "status": "fallback",
                    "reason": "pair_budget",
                    "owner": "greedy_nary",
                },
            ],
        )

    def test_dphyper_stability_separates_regression_and_native_fallback(self) -> None:
        records = [
            {
                "case_id": "app:1",
                "native": {"status": "ok", "elapsed_ms": 10.0},
                "replacement": {
                    "status": "ok",
                    "elapsed_ms": 12.0,
                    "dphyper_events": [
                        {"status": "applied", "enumeration": "simplified"},
                        {
                            "status": "fallback",
                            "reason": "pair_budget",
                            "owner": "greedy_nary",
                        },
                    ],
                },
            },
            {
                "case_id": "app:2",
                "native": {"status": "ok", "elapsed_ms": 10.0},
                "replacement": {
                    "status": "query_error",
                    "elapsed_ms": 11.0,
                    "dphyper_events": [],
                },
            },
            {
                "case_id": "app:3",
                "native": {"status": "ok", "elapsed_ms": 10.0},
                "replacement": {
                    "status": "statement_timeout",
                    "elapsed_ms": 60000.0,
                    "dphyper_events": [],
                },
            },
        ]

        summary = summarize("app", records)

        self.assertEqual(summary["replacement_regressions"], ["app:2"])
        self.assertEqual(summary["replacement_timeouts"], ["app:3"])
        self.assertEqual(summary["dphyper_applied_queries"], 1)
        self.assertEqual(summary["dphyper_simplified_queries"], 1)
        self.assertEqual(summary["fallback_reasons"], {"pair_budget": 1})
        self.assertEqual(summary["greedy_fallback_events"], 1)
        self.assertEqual(summary["dpv2_fallback_events"], 0)

    def test_corpus_replay_uses_bounded_dphyper_defaults(self) -> None:
        with patch.object(
            sys,
            "argv",
            [
                "run_trace_corpus.py",
                "manifest.jsonl",
                "rules.txt",
                "schema.sql",
                "--pg-config",
                "/tmp/pg_config",
                "--output-dir",
                "/tmp/output",
            ],
        ):
            args = parse_args()

        self.assertEqual(args.dphyper, "off")
        self.assertEqual(args.dphyper_shadow, "on")
        self.assertEqual(args.dphyper_pair_budget, 100)
        self.assertEqual(args.dphyper_edge_budget, 100000)
        self.assertIsNone(args.policy)
        self.assertFalse(args.strict_trigger_set)

    def test_statement_timeout_has_its_own_failure_class(self) -> None:
        self.assertEqual(
            failed_query_status("ERROR: canceling statement due to statement timeout"),
            "timeout",
        )
        self.assertEqual(failed_query_status("ERROR: bad query"), "query_error")

    def test_trace_metrics_uses_cumulative_rule_maxima(self) -> None:
        records = [
            {
                "kind": "memo_summary",
                "groups": 10,
                "duplicate_groups": 1,
                "group_expressions": 20,
            },
            {
                "kind": "rule_summary",
                "rule_id": 2,
                "binding_attempts": 5,
                "generated_alternatives": 1,
                "duplicate_alternatives": 2,
                "memo_inserted_alternatives": 1,
                "memo_duplicate_alternatives": 0,
                "memo_cycle_rejected_alternatives": 0,
                "budget_exhausted": 0,
                "budget_skipped": 0,
            },
            {
                "kind": "memo_summary",
                "groups": 12,
                "duplicate_groups": 3,
                "group_expressions": 18,
            },
            {
                "kind": "rule_summary",
                "rule_id": 2,
                "binding_attempts": 8,
                "generated_alternatives": 2,
                "duplicate_alternatives": 2,
                "memo_inserted_alternatives": 1,
                "memo_duplicate_alternatives": 1,
                "memo_cycle_rejected_alternatives": 2,
                "budget_exhausted": 1,
                "budget_skipped": 4,
            },
            {
                "kind": "rule_summary",
                "rule_id": 6,
                "binding_attempts": 3,
                "generated_alternatives": 1,
                "duplicate_alternatives": 0,
                "memo_inserted_alternatives": 1,
                "memo_duplicate_alternatives": 0,
                "memo_cycle_rejected_alternatives": 0,
                "budget_exhausted": 0,
                "budget_skipped": 0,
            },
        ]

        self.assertEqual(
            trace_metrics(records),
            {
                "memo_stages": 2,
                "peak_groups": 12,
                "peak_duplicate_groups": 3,
                "peak_group_expressions": 20,
                "rules_attempted": 2,
                "binding_attempts": 11,
                "generated_alternatives": 3,
                "duplicate_alternatives": 2,
                "memo_inserted_alternatives": 2,
                "memo_duplicate_alternatives": 1,
                "memo_cycle_rejected_alternatives": 2,
                "budget_exhausted": 1,
                "budget_skipped": 4,
            },
        )

    def test_alignment_summary_separates_subset_and_exact_sets(self) -> None:
        cases = [
            {
                "missing_rewritten": [],
                "missing_capable": [],
                "inconclusive_budget": [],
                "candidate_extra": [],
            },
            {
                "missing_rewritten": [],
                "missing_capable": [],
                "inconclusive_budget": [],
                "candidate_extra": [17],
            },
            {
                "missing_rewritten": [6],
                "missing_capable": [6],
                "inconclusive_budget": [],
                "candidate_extra": [17],
            },
        ]
        records = [
            {"kind": "application", "status": "applied_rbo"},
            {"kind": "application", "status": "duplicate"},
        ]

        self.assertEqual(
            alignment_summary(cases, records),
            {
                "comparable": 3,
                "subset_aligned": 2,
                "capability_subset_aligned": 2,
                "exact_trigger_set": 1,
                "missing_rule_distribution": {6: 1},
                "missing_capability_distribution": {6: 1},
                "extra_rule_distribution": {17: 2},
                "priority_conflicts": [],
                "application_status_distribution": {
                    "applied_rbo": 1,
                    "duplicate": 1,
                },
            },
        )

    def test_alignment_summary_reports_priority_conflicts(self) -> None:
        records = [
            {
                "kind": "application",
                "rule_id": 32,
                "status": "applicable_rbo",
                "selected_rule_id": 21,
            },
            {
                "kind": "application",
                "rule_id": 32,
                "status": "applicable_rbo",
                "selected_rule_id": 21,
            },
        ]

        summary = alignment_summary([], records)

        self.assertEqual(
            summary["priority_conflicts"],
            [{"selected_rule_id": 21, "applicable_rule_id": 32, "count": 2}],
        )

    def test_manifest_rule_ids_must_exist_in_supplied_rule_set(self) -> None:
        cases = [
            {
                "expected_applications": [
                    {"rule_id": 2, "status": "applied"},
                    {"rule_id": 5, "status": "applied"},
                    {"rule_id": 6, "status": "applied"},
                ]
            }
        ]
        with tempfile.TemporaryDirectory() as directory:
            rules = Path(directory) / "rules.txt"
            rules.write_text(
                "# comment\n"
                "source|target|\n"
                "\n"
                "source2|target2|\n"
                "source3|target3|\tNEQ\n"
                "source4|target4|\tEQ\n",
                encoding="utf-8",
            )

            self.assertEqual(rule_count(rules), 3)
            with self.assertRaisesRegex(ValueError, "5.*generated together"):
                validate_rule_ids(cases, rules)

    def test_e2e_can_force_a_physical_xform_path_without_result_rows(self) -> None:
        self.assertEqual(
            disabled_xform_settings(
                {"disable_xforms": ["CXformImplementLeftAntiSemiJoin"]}
            ),
            "DO $dsl$ BEGIN IF disable_xform("
            "'CXformImplementLeftAntiSemiJoin') IS DISTINCT FROM "
            "'CXformImplementLeftAntiSemiJoin is disabled' THEN RAISE EXCEPTION "
            "'failed to disable xform: CXformImplementLeftAntiSemiJoin'; END IF; END $dsl$;",
        )
        self.assertEqual(
            disabled_xform_settings(
                {"disable_xforms": ["CXformRewrite"]},
                ["CXformRewrite", "CXformOther"],
            ).count("disable_xform("),
            2,
        )

    def test_e2e_rejects_unsafe_xform_names(self) -> None:
        with self.assertRaisesRegex(ValueError, "invalid xform name"):
            disabled_xform_settings({"disable_xforms": ["x'); DROP TABLE t; --"]})

    def test_postgres_unique_indexes_become_global_key_metadata(self) -> None:
        schema = (
            "CREATE TABLE t(a integer, b integer); "
            "CREATE UNIQUE INDEX t_ab_idx ON t(a, b); "
            "CREATE UNIQUE INDEX t_partial_idx ON t(a) WHERE b > 0;"
        )

        converted = postgres_schema(schema)
        _, unique_keys = schema_catalog(converted)

        self.assertIn("ADD CONSTRAINT t_ab_idx UNIQUE (a, b)", converted)
        self.assertNotIn("t_partial_idx", converted)
        self.assertEqual(unique_keys["t"], {("a", "b")})

    def test_reads_compact_trace_from_postgresql_log(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            trace = Path(directory) / "pgorca.log"
            trace.write_text(
                "unrelated PostgreSQL output\n"
                'LOG:  DSL_TRACE {"kind":"application","engine":"pgorca",'
                '"rule_id":8,"status":"applied","binding_count":3}\n',
                encoding="utf-8",
            )

            self.assertEqual(
                read_records(trace),
                [
                    {
                        "kind": "application",
                        "engine": "pgorca",
                        "rule_id": 8,
                        "status": "applied",
                        "binding_count": 3,
                    }
                ],
            )

    def test_match_without_rewrite_is_reported_missing(self) -> None:
        reference = [{"kind": "application", "rule_id": 8, "status": "applied"}]
        candidate = [
            {
                "kind": "application",
                "rule_id": 8,
                "status": "constraint_rejected",
            }
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["shared_matched"], [8])
        self.assertEqual(report["missing_rewritten"], [8])

    def test_equivalent_duplicate_satisfies_reference_rewrite(self) -> None:
        reference = [{"kind": "application", "rule_id": 8, "status": "applied"}]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "duplicate"}
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["shared_matched"], [8])
        self.assertEqual(report["shared_rewritten"], [8])
        self.assertEqual(report["missing_rewritten"], [])

    def test_bottom_up_rbo_application_satisfies_reference_rewrite(self) -> None:
        reference = [{"kind": "application", "rule_id": 8, "status": "applied"}]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "applied_rbo"}
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["shared_matched"], [8])
        self.assertEqual(report["shared_rewritten"], [8])
        self.assertEqual(report["missing_rewritten"], [])

    def test_losing_rbo_alternative_is_capability_not_replacement(self) -> None:
        reference = [{"kind": "application", "rule_id": 8, "status": "applied"}]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "applicable_rbo"}
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["missing_rewritten"], [8])
        self.assertEqual(report["shared_capable"], [8])
        self.assertEqual(report["missing_capable"], [])

    def test_budget_exhausted_is_matched_but_inconclusive(self) -> None:
        reference = [{"kind": "application", "rule_id": 8, "status": "applied"}]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "budget_exhausted"}
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["missing_matched"], [])
        self.assertEqual(report["inconclusive_budget"], [8])
        self.assertEqual(report["missing_rewritten"], [])

    def test_budget_skipped_is_not_a_match_but_is_inconclusive(self) -> None:
        reference = [{"kind": "application", "rule_id": 8, "status": "applied"}]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "budget_skipped"}
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["missing_matched"], [8])
        self.assertEqual(report["inconclusive_budget"], [8])
        self.assertEqual(report["missing_rewritten"], [])

    def test_cascades_budget_makes_downstream_missing_rule_inconclusive(self) -> None:
        reference = [
            {"kind": "application", "rule_id": 8, "status": "applied"},
            {"kind": "application", "rule_id": 9, "status": "applied"},
        ]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "budget_skipped"}
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["inconclusive_budget"], [8, 9])
        self.assertEqual(report["missing_rewritten"], [])

    def test_rule_summary_budget_also_marks_search_inconclusive(self) -> None:
        reference = [{"kind": "application", "rule_id": 9, "status": "applied"}]
        candidate = [
            {
                "kind": "rule_summary",
                "rule_id": 8,
                "budget_exhausted": 0,
                "budget_skipped": 12,
            }
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertTrue(report["search_budget_limited"])
        self.assertEqual(report["candidate_budget_limited"], [8])
        self.assertEqual(report["inconclusive_budget"], [9])
        self.assertEqual(report["missing_rewritten"], [])

    def test_search_summaries_do_not_change_rule_alignment(self) -> None:
        reference = [{"kind": "application", "rule_id": 8, "status": "applied"}]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "applied"},
            {
                "kind": "memo_summary",
                "groups": 12,
                "group_expressions": 18,
            },
            {
                "kind": "rule_summary",
                "rule_id": 8,
                "binding_attempts": 7,
                "generated_alternatives": 1,
            },
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["shared_rewritten"], [8])
        self.assertEqual(report["candidate_extra"], [])

    def test_cascades_extra_rewrite_does_not_hide_missing_reference(self) -> None:
        reference = [
            {"kind": "application", "rule_id": 8, "status": "applied"},
            {"kind": "application", "rule_id": 9, "status": "applied"},
        ]
        candidate = [
            {"kind": "application", "rule_id": 8, "status": "applied"},
            {"kind": "application", "rule_id": 42, "status": "applied"},
        ]

        report = compare(reference, candidate, "rule_id")

        self.assertEqual(report["missing_rewritten"], [9])
        self.assertEqual(report["candidate_extra"], [42])

    def test_manifest_redacts_rule_and_plan_material(self) -> None:
        records = [
            {
                "kind": "query",
                "case_id": "case:1",
                "query": "SELECT 1",
                "schema": "PRIVATE_SCHEMA",
            },
            {
                "kind": "application",
                "case_id": "case:1",
                "rule_id": 17,
                "status": "applied",
                "rule": "PRIVATE_RULE",
                "bindings": {"PRIVATE_BINDING": "value"},
                "source": "PRIVATE_SOURCE_PLAN",
                "target": "PRIVATE_TARGET_PLAN",
            },
        ]

        manifest = build_manifest(records, maximum=0)
        rendered = json.dumps(manifest)

        self.assertEqual(
            manifest,
            [
                {
                    "kind": "differential_case",
                    "case_id": "case:1",
                    "query": "SELECT 1",
                    "reference_applications": [{"rule_id": 17, "status": "applied"}],
                }
            ],
        )
        for secret in (
            "PRIVATE_SCHEMA",
            "PRIVATE_RULE",
            "PRIVATE_BINDING",
            "PRIVATE_SOURCE_PLAN",
            "PRIVATE_TARGET_PLAN",
        ):
            self.assertNotIn(secret, rendered)

    def test_manifest_can_replace_query_dialect_and_case_prefix(self) -> None:
        records = [
            {
                "kind": "query",
                "case_id": "source.sql:2",
                "query": "SELECT `i` FROM `t`",
            },
            {
                "kind": "application",
                "case_id": "source.sql:2",
                "rule_id": 7,
                "status": "applied",
            },
        ]

        manifest = build_manifest(
            records,
            maximum=0,
            case_prefix="sample",
            translated_queries=["", 'SELECT "i" FROM "t"'],
        )

        self.assertEqual(manifest[0]["case_id"], "sample:2")
        self.assertEqual(manifest[0]["query"], 'SELECT "i" FROM "t"')

    def test_public_and_private_manifest_shapes_share_the_same_oracle(self) -> None:
        cases = [
            {
                "kind": "differential_case",
                "case_id": "public",
                "query": "SELECT 1",
                "expected_applications": [{"rule_id": 3, "status": "applied"}],
            },
            {
                "kind": "differential_case",
                "case_id": "private",
                "query": "SELECT 2",
                "reference_applications": [{"rule_id": 4, "status": "duplicate"}],
            },
        ]
        with tempfile.TemporaryDirectory() as directory:
            manifest_path = Path(directory) / "cases.jsonl"
            manifest_path.write_text(
                "".join(json.dumps(case) + "\n" for case in cases), encoding="utf-8"
            )
            loaded = read_manifest(manifest_path)

        self.assertEqual(reference_records(loaded[0])[0]["rule_id"], 3)
        self.assertEqual(reference_records(loaded[1])[0]["rule_id"], 4)
        self.assertEqual(reference_records(loaded[1])[0]["status"], "duplicate")

    def test_manifest_without_an_oracle_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            manifest_path = Path(directory) / "empty-oracle.jsonl"
            manifest_path.write_text(
                json.dumps(
                    {
                        "kind": "differential_case",
                        "case_id": "false-positive",
                        "query": "SELECT 1",
                        "expected_applications": [],
                    }
                )
                + "\n",
                encoding="utf-8",
            )

            with self.assertRaisesRegex(ValueError, "at least one expected/reference"):
                read_manifest(manifest_path)

    def test_parameter_count_ignores_literals_identifiers_and_comments(self) -> None:
        query = (
            "SELECT '$9', \"$8\" FROM t WHERE a = $2 "
            "/* $7 */ AND b = $1 -- $6\n"
        )

        self.assertEqual(parameter_count(query), 2)

    def test_parameterized_trace_uses_explain_generic_plan(self) -> None:
        rendered = render_trace_query("SELECT * FROM t WHERE a = $1 LIMIT $2")

        self.assertEqual(
            rendered,
            "EXPLAIN (GENERIC_PLAN, COSTS OFF)\n"
            "SELECT * FROM t WHERE a = $1 LIMIT $2;\n",
        )

    def test_plain_trace_query_is_explained_directly(self) -> None:
        self.assertEqual(
            render_trace_query("SELECT * FROM t;"),
            "EXPLAIN (COSTS OFF)\nSELECT * FROM t;\n",
        )

    def test_orca_fallback_is_not_counted_as_missing_dsl_rewrite(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "case.log"
            log.write_text(
                "NOTICE: Falling back to Postgres-based planner because GPORCA "
                "does not support the following feature: DISTINCT ON\n",
                encoding="utf-8",
            )

            self.assertEqual(
                orca_fallback_reason(log),
                "Falling back to Postgres-based planner because GPORCA does not "
                "support the following feature: DISTINCT ON",
            )

    def test_internal_orca_fallback_without_standard_notice_is_detected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "case.log"
            log.write_text(
                '2026-01-01,THD000,ERROR,"Query-to-DXL Translation failed",\n'
                " Seq Scan on t\n",
                encoding="utf-8",
            )

            self.assertEqual(
                orca_fallback_reason(log), "Query-to-DXL Translation failed"
            )

    def test_orca_plan_marker_wins_when_no_fallback_was_logged(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "case.log"
            log.write_text("Result\n Optimizer: pg_orca\n", encoding="utf-8")

            self.assertIsNone(orca_fallback_reason(log))


class RuleExampleExportTest(unittest.TestCase):
    def test_relation_workload_freezes_exact_holdout_inputs(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'source.sql').write_text('SELECT * FROM l UNION ALL SELECT * FROM r')
            (root / 'target.sql').write_text('SELECT * FROM l UNION SELECT * FROM r')
            (root / 'schema.sql').write_text('CREATE TABLE data(k int);')
            (root / 'setup.sql').write_text('INSERT INTO data VALUES (1);')
            (root / 'left.sql').write_text('SELECT k FROM data WHERE k > 0')
            (root / 'right.sql').write_text('SELECT k FROM data WHERE k < 2')
            spec = {'schema_version': 1, 'workload': 'held_app', 'template': 'setop_rule',
                    'parameter_design': {'axis': 'shape'},
                    'source_sql': 'source.sql', 'target_sql': 'target.sql',
                    'schema_sql': 'schema.sql', 'setup_sql': ['setup.sql'],
                    'cases': [{'id': 'filters', 'split': 'holdout',
                               'parameters': {'shape': 'filter'},
                               'relations': {'l': 'left.sql', 'r': 'right.sql'}}]}
            path = root / 'design.json'
            path.write_text(json.dumps(spec))
            manifest = write_relation_workload(path, root / 'out')
            self.assertEqual('predeclared_application_case', manifest['sampling_unit'])
            self.assertEqual('holdout', manifest['cases'][0]['split'])
            self.assertEqual({'shape': 'filter'}, manifest['cases'][0]['parameters'])
            self.assertIn('k > 0', (root / 'out/held_app/sql/filters.sql').read_text())
            self.assertIn('UNION', (root / 'out/checks/filters_target.sql').read_text())
            self.assertIn('EXCEPT ALL', (root / 'out/checks/filters_equivalence.sql').read_text())
            spec['cases'][0]['relations'].pop('r')
            path.write_text(json.dumps(spec))
            with self.assertRaisesRegex(ValueError, 'every relation'):
                write_relation_workload(path, root / 'bad')

    def test_wide_example_keeps_union_row_and_projects_a_proper_subset(self):
        import sqlglot
        from sqlglot import exp
        example = render_example('CREATE TABLE t(a INT, b INT); CREATE TABLE u(x INT, y INT);',
            'SELECT DISTINCT a FROM (SELECT a,b FROM t UNION SELECT x,y FROM u) v',
            'SELECT a FROM t UNION SELECT x FROM u', 'wide_')
        source = sqlglot.parse_one(example['source'], read='postgres')
        target = sqlglot.parse_one(example['target'], read='postgres')
        self.assertEqual(len(source.selects), 1)
        self.assertEqual(len(source.find(exp.Union).left.selects), 2)
        self.assertEqual(len(target.left.selects), 1)
        for create in sqlglot.parse(example['schema'], read='postgres'):
            self.assertEqual(len(create.this.expressions), 2)

    def test_relation_instantiation_is_simultaneous_and_preserves_aliases(self):
        import sqlglot
        from sqlglot import exp
        sql = 'SELECT a.k, b.k, "Odd Name".k FROM t a JOIN t b ON a.k=b.k CROSS JOIN "Odd Name"'
        replacement = {'t': 'SELECT * FROM t WHERE k IS NOT NULL',
                       'Odd Name': 'SELECT * FROM "Odd Name" WHERE k > 0'}
        tree = sqlglot.parse_one(instantiate_relations(sql, replacement), read='postgres')
        subqueries = list(tree.find_all(exp.Subquery))
        self.assertEqual([s.alias for s in subqueries], ['a', 'b', 'Odd Name'])
        self.assertEqual(len(list(tree.find_all(exp.Table))), 3)
        self.assertEqual([c.sql() for c in tree.selects], ['a.k', 'b.k', '"Odd Name".k'])
        for original, mapping in [('WITH t AS (SELECT 1) SELECT * FROM t', replacement),
                                  ('SELECT * FROM public.t', replacement),
                                  ('SELECT * FROM missing', replacement),
                                  ('SELECT * FROM t', {'t': 'DELETE FROM t'}),
                                  ('SELECT * FROM t', {'t': 'SELECT k INTO copy FROM t'}),
                                  ('SELECT * FROM t', {'t': 'SELECT 1; SELECT 2'}),
                                  ('SELECT 1', replacement)]:
            with self.assertRaises(ValueError):
                instantiate_relations(original, mapping)

    def test_setop_examples_align_by_position_and_reject_missing_columns(self):
        ddl = 'CREATE TABLE l (a INT); CREATE TABLE r (b INT)'
        source = 'SELECT DISTINCT a FROM (SELECT a FROM l UNION ALL SELECT b FROM r) u'
        target = 'SELECT DISTINCT a FROM l UNION SELECT DISTINCT b FROM r'
        pair = render_example(ddl, source, target, 'union_')
        self.assertIn('UNION ALL', pair['source'])
        self.assertIn('"union_l"', pair['source'])
        self.assertIn('"union_r"', pair['target'])
        self.assertIn('NULL', pair['setup'])
        invalid = 'SELECT a, a FROM l UNION ALL SELECT b FROM r'
        with self.assertRaisesRegex(ValueError, 'set-op input arity'):
            render_example(ddl, invalid, invalid, 'union_')

    def test_postgres_oracle_rejects_common_mode_error_and_missing_result(self):
        args = SimpleNamespace(port=1, timeout=60)
        # Both ORCA modes agree on an incorrect duplicate NULL. PG deduplicates it.
        wrong = {'rows_rc': 0, **copy_result_summary('\n\n1\n')}
        with tempfile.TemporaryDirectory() as temporary, patch(
                'ml_orca.collect.run_workload_comparison.psql', return_value=('\n1\n', '', 0, 1.0)) as run:
            result = collect_postgres_oracle(args, Path('psql'), Path('/tmp'), 'db',
                'SELECT DISTINCT a FROM t', Path(temporary), {'native': wrong, 'replacement': wrong})
            self.assertFalse(result['valid'])
            self.assertEqual(result['mode_bag_equal'], {'native': False, 'replacement': False})
            self.assertIn('pg_orca.enable_orca=off', run.call_args.args[4])
            good = {'rows_rc': 0, **copy_result_summary('\n1\n')}
            result = collect_postgres_oracle(args, Path('psql'), Path('/tmp'), 'db',
                'SELECT DISTINCT a FROM t', Path(temporary), {'native': good, 'replacement': good})
            self.assertTrue(result['valid'])
            # Matching bags cannot excuse a wrong ORDER BY result.
            result = collect_postgres_oracle(args, Path('psql'), Path('/tmp'), 'db',
                'SELECT DISTINCT a FROM t ORDER BY a', Path(temporary),
                {'native': {**good, 'rows_hash': 'incorrect-order'}})
            self.assertTrue(result['mode_bag_equal']['native'])
            self.assertFalse(result['valid'])
            run.return_value = ('', 'ERROR: failed', 1, 1.0)
            result = collect_postgres_oracle(args, Path('psql'), Path('/tmp'), 'db',
                'SELECT DISTINCT a FROM t', Path(temporary), {'native': good, 'replacement': good})
            self.assertFalse(result['valid'])
            self.assertIsNone(result['rows_bag_hash'])

    def test_report_retains_native_interference_and_missing_memo_counts(self):
        design = {'schema_crc32': 'schema', 'setup_crc32': 'setup', 'counts': {'ok': 1},
                  'limitations': [], 'examples': [{'line': 1, 'status': 'ok',
                      'queries': {s: {'crc32': s} for s in ('source', 'target')}}]}
        row = {'rule_id': 1, 'rule_hash': '0123456789abcdef', 'status': 'ready_cbo',
               'direct_insertions': None}
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            (output / 'manifest.json').write_text(json.dumps(design))
            (output / 'summary.json').write_text(json.dumps({'fixture': {
                'schema_crc32': 'schema', 'setup': {'crc32': 'setup'}}}))
            for side in ('source', 'target'):
                folder = output / 'rule_examples' / f'r1_{side}'
                folder.mkdir(parents=True)
                case = {'query_crc32': side, 'forbidden_native_origins': ['native-rule'],
                        'outcome_equal': True, 'rows_bag_equal': True,
                        'join_enumeration_replaced': False,
                        'stats_experiments': [{'modes': {'replacement': {'stats_events': []}}}],
                        'modes': {m: {'rows_rc': 0, 'rows_bag_hash': 'same'} for m in ('native', 'replacement')}}
                (folder / 'comparison.json').write_text(json.dumps(case))
            plotting = MagicMock()
            plotting.subplots.return_value = (MagicMock(), [MagicMock(), MagicMock()])
            with patch('ml_orca.experiments.plot_stats_sweep.chinese_plotting', return_value=plotting), patch(
                    'ml_orca.trace.profile_rule_candidates.candidate_evidence', return_value={
                        'complete': True, 'exclusions': [], 'rows': [row]}):
                destination = output / 'new-audit'
                report = summarize_examples(output, output, None, destination)
            self.assertTrue((destination / '生成场景验证.json').is_file())
            self.assertFalse((output / '生成场景验证.json').exists())
            source = report['examples'][0]['sides']['source']
            self.assertEqual(source['forbidden_native_origins'], ['native-rule'])
            self.assertIsNone(source['direct_insertions'])
            self.assertFalse(report['valid'])
            for side in ('source', 'target'):
                path = output / 'rule_examples' / f'r1_{side}' / 'comparison.json'
                case = json.loads(path.read_text())
                case.update(forbidden_native_origins=[], join_enumeration_replaced=True,
                            artifact_provenance={'endpoints_equal': False})
                path.write_text(json.dumps(case))
            with patch('ml_orca.experiments.plot_stats_sweep.chinese_plotting', return_value=plotting), patch(
                    'ml_orca.trace.profile_rule_candidates.candidate_evidence', return_value={
                        'complete': True, 'exclusions': [], 'rows': [row]}):
                report = summarize_examples(output, output, None, destination)
            self.assertFalse(report['valid'])
            self.assertIn('experiment_artifacts_changed', report['examples'][0]['sides']['source']['exclusions'])

    def test_typed_pair_and_output_arity_guard(self):
        import sqlglot
        from sqlglot import exp

        ddl = 'CREATE TABLE t (a INT UNIQUE NOT NULL, b INT)'
        pair = render_example(ddl, 'SELECT DISTINCT a FROM t', 'SELECT a FROM t', 'seed_')
        self.assertIn('"seed_t"', pair['schema'])
        self.assertIn('UNIQUE NOT NULL', pair['schema'])
        self.assertIn('NULL', pair['setup'])
        inserts = sqlglot.parse_one(pair['setup'], read='postgres')
        rows = inserts.expression.expressions
        self.assertEqual(len(rows), 8)
        keys = [r.expressions[0].this for r in rows]
        self.assertEqual(len(set(keys)), 8)
        self.assertTrue(all(not isinstance(r.expressions[0], exp.Null) for r in rows))
        comparison = sqlglot.parse_one(pair['equivalence'], read='postgres')
        differences = list(comparison.find_all(exp.Except))
        self.assertEqual(len(differences), 2)
        self.assertTrue(all(d.args['distinct'] is False for d in differences))
        with self.assertRaisesRegex(ValueError, 'output arity'):
            render_example(ddl, 'SELECT a FROM t', 'SELECT * FROM t', 'seed_')
        with self.assertRaisesRegex(ValueError, 'integer'):
            render_example('CREATE TABLE t (a TEXT)', 'SELECT a FROM t', 'SELECT a FROM t', 'seed_')

    def test_adapter_keeps_every_failure_in_denominator(self):
        import base64

        message = base64.b64encode(b'unsupported constraint').decode()
        record = f'7\tsupported_domain\t{message}\n'
        self.assertEqual(decode_rule_examples(record, {7: 'rule'})[0]['payload'],
                         ['unsupported constraint'])
        for invalid in ('', record + record, record.replace('7\t', '8\t'),
                        record.replace('supported_domain', 'ok')):
            with self.assertRaises(ValueError):
                decode_rule_examples(invalid, {7: 'rule'})

    def test_example_unique_is_a_strict_key_not_nullable_sql_unique(self):
        import sqlglot
        from sqlglot import exp

        pair = render_example('CREATE TABLE t (a INT UNIQUE)',
                              'SELECT DISTINCT a FROM t', 'SELECT * FROM t', 'key_')
        self.assertIn('UNIQUE NOT NULL', pair['schema'])
        rows = sqlglot.parse_one(pair['setup'], read='postgres').expression.expressions
        values = [row.expressions[0] for row in rows]
        self.assertTrue(all(not isinstance(v, exp.Null) for v in values))
        self.assertEqual(len({v.sql() for v in values}), len(rows))


class RuleDROTest(unittest.TestCase):
    def test_tv_transfer_against_all_finite_distribution_pairs(self):
        from collections import Counter
        from fractions import Fraction as F
        from itertools import combinations_with_replacement
        distributions = list(combinations_with_replacement((-1, 0, 1), 4))
        for p in distributions:
            for q in distributions:
                pc, qc = Counter(p), Counter(q)
                rho = sum(F(abs(pc[x] - qc[x]), 8) for x in (-1, 0, 1))
                for threshold in (-2, -1, 0, 1, 2):
                    for tail in ('below', 'above'):
                        bad = lambda x: x < threshold if tail == 'below' else x > threshold
                        source = {'mean_lower': F(sum(p), 4), 'violation_upper': F(sum(map(bad, p)), 4)}
                        shifted = tv_shift_bounds(source, (-1, 1), distance=rho, threshold=threshold, tail=tail)
                        self.assertLessEqual(F(shifted['mean_lower']), F(sum(q), 4))
                        self.assertGreaterEqual(F(shifted['violation_upper']), F(sum(map(bad, q)), 4))

    def test_tv_transfer_support_and_drift_are_not_inferred_from_data(self):
        source = {'mean_lower': 0, 'violation_upper': 0}
        self.assertEqual(tv_shift_bounds(source, (0, 0), distance=1, threshold=0, tail='below')['violation_upper'], 0)
        for change in ({'distance': -.1}, {'distance': 1.1}, {'distance': True}, {'tail': 'bad'},
                       {'bounds': {**source, 'mean_lower': 2}}, {'threshold': 3}):
            with self.assertRaises(ValueError):
                tv_shift_bounds(**{'bounds': source, 'support': (-1, 1), 'distance': 0,
                                   'threshold': 0, 'tail': 'below', **change})
        # Equal mixture weights do NOT control a changed conditional kernel:
        # source outcome +1 -> target -1 can have outcome TV=1, not weight TV=0.
        unchanged = tv_shift_bounds({'mean_lower': 1, 'violation_upper': 0}, (-1, 1),
                                   distance=0, threshold=0, tail='below')
        self.assertGreater(unchanged['mean_lower'], -1)
        # Move one quarter of a +1 atom to -1: both bounds are attained.
        quarter = tv_shift_bounds({'mean_lower': 1, 'violation_upper': 0}, (-1, 1),
                                 distance=.25, threshold=0, tail='below')
        self.assertEqual((quarter['mean_lower'], quarter['violation_upper']), (.5, .25))
        full = tv_shift_bounds({'mean_lower': 1, 'violation_upper': 0}, (-1, 1),
                              distance=1, threshold=0, tail='below')
        self.assertEqual((full['mean_lower'], full['violation_upper']), (-1, 1))

    def test_cdf_extrema_against_exhaustive_probability_simplex(self):
        from fractions import Fraction as F
        from itertools import combinations_with_replacement

        # Enumerate ALL quarter-mass distributions on {0,1,2}. For these eta
        # values the CDF extremizers are on this grid, so this is an exact oracle
        # independent of the implementation's sorted mass transfer.
        distributions = list(combinations_with_replacement(range(3), 4))
        for values in distributions:
            for eta in (F(0), F(1, 4), F(1, 2), F(1)):
                feasible = [q for q in distributions if all(
                    abs(F(sum(x <= t for x in q) - sum(x <= t for x in values), 4)) <= eta
                    for t in (0, 1, 2))]
                for threshold in (F(-1), F(0), F(1, 2), F(1), F(3, 2), F(2), F(3)):
                    for tail in ('below', 'above'):
                        bound = cdf_metric_bounds(values, (0, 2), bandwidth=eta, threshold=threshold, tail=tail)
                        worst = max(F(sum(x < threshold if tail == 'below' else x > threshold for x in q), 4)
                                    for q in feasible)
                        self.assertEqual(bound['violation_upper'], worst)
                        self.assertEqual(bound['mean_lower'], min(F(sum(q), 4) for q in feasible))
                        self.assertEqual(bound['mean_upper'], max(F(sum(q), 4) for q in feasible))
                        w1 = metric_bounds(values, (0, 2), radius=2*eta, threshold=threshold, tail=tail)
                        self.assertLessEqual(bound['violation_upper'], w1['violation_upper'])
                        self.assertGreaterEqual(bound['mean_lower'], w1['mean_lower'])
                        self.assertLessEqual(bound['mean_upper'], w1['mean_upper'])

    def test_cdf_atoms_support_and_coverage_are_not_w1_drift_robustness(self):
        from fractions import Fraction as F

        result = cdf_metric_bounds([0], (-1, 1), bandwidth=F(1, 10), threshold=0, tail='below')
        self.assertAlmostEqual(result['violation_upper'], 0.1)
        # Arbitrarily small W1 movement of a boundary atom can violate with
        # probability one. A stationary CDF band does NOT cover that drift.
        self.assertEqual(metric_bounds([0], (-1, 1), radius=1e-12,
                                       threshold=0, tail='below')['violation_upper'], 1)
        for eta in (F(0), F(1, 3), F(1)):
            for threshold, expected in ((0, 0), (1, 1)):
                self.assertEqual(cdf_metric_bounds([0], (0, 0), bandwidth=eta,
                                                   threshold=threshold, tail='below')['violation_upper'], expected)
        for eta in (-1, 2, True, float('nan')):
            with self.assertRaises(ValueError):
                cdf_metric_bounds([0], (0, 1), bandwidth=eta, threshold=0, tail='below')
        for n in (6, 20, 50):
            eta = dkw_w1_radius(n, (0, 1), beta=F(1, 20), comparisons=3)
            covered = F(0)
            for k in range(n + 1):
                values = [1]*k + [0]*(n-k)
                result = cdf_metric_bounds(values, (0, 1), bandwidth=eta, threshold=F(1, 2), tail='above')
                if F(result['mean_lower']) <= F(1, 2) <= F(result['mean_upper']) and F(result['violation_upper']) >= F(1, 2):
                    covered += F(math.comb(n, k), 2**n)
            self.assertGreaterEqual(covered**3, F(19, 20))

    def test_transport_bounds_against_independent_exact_dual(self):
        from fractions import Fraction as F
        from itertools import combinations_with_replacement

        # The piecewise-linear dual minimizes over lambda=0 and all kinks
        # 1/distance, independently of the primal sorted transport algorithm.
        for values in combinations_with_replacement(range(-1, 4), 3):
            for threshold in (0, 1, 2):
                for radius in (F(0), F(1, 100), F(1, 3), F(2)):
                    distances = [max(F(0), F(v - threshold)) for v in values]
                    lambdas = [F(0), *(1 / d for d in distances if d)]
                    empirical = F(sum(v < threshold for v in values), len(values))
                    dual = min(lam * radius + sum(max(F(0), 1 - lam * d)
                                                 for d in distances) / len(values)
                               for lam in lambdas) if radius else empirical
                    result = metric_bounds(values, (-1, 3), radius=radius,
                                           threshold=threshold, tail='below')
                    self.assertGreaterEqual(F(result['violation_upper']), dual)
                    self.assertLessEqual(result['violation_upper'], math.nextafter(float(dual), math.inf))
                    mean = F(sum(values), len(values))
                    self.assertLessEqual(F(result['mean_lower']), max(-1, mean - radius))
                    self.assertGreaterEqual(F(result['mean_upper']), min(3, mean + radius))
                    reflected = metric_bounds([-v for v in reversed(values)], (-3, 1), radius=radius,
                                              threshold=-threshold, tail='above')
                    self.assertEqual(result['violation_upper'], reflected['violation_upper'])
                    self.assertEqual(result['mean_lower'], -reflected['mean_upper'])

    def test_strict_boundaries_support_and_validation(self):
        from fractions import Fraction as F

        def bound(values, support=(-1, 1), radius=0, threshold=0, tail='below'):
            return metric_bounds(values, support, radius=radius, threshold=threshold, tail=tail)

        self.assertEqual(bound([0])['violation_upper'], 0)
        self.assertEqual(bound([0], radius=math.ulp(0.0))['violation_upper'], 1)
        self.assertEqual(bound([0], support=(0, 1), radius=1)['violation_upper'], 0)
        self.assertEqual(bound([0], support=(0, 0), radius=1)['violation_upper'], 0)
        self.assertEqual(bound([0], threshold=2, radius=1)['violation_upper'], 1)
        self.assertEqual(bound([1], radius=F(1, 4))['violation_upper'], 0.25)
        self.assertEqual(bound([1], radius=2)['violation_upper'], 1)
        for options in ({'values': []}, {'values': [2]}, {'values': [None]}, {'values': [True]},
                        {'values': [float('nan')]}, {'values': [float('inf')]},
                        {'values': [0], 'support': (1, -1)}, {'values': [0], 'support': (0,)},
                        {'values': [0], 'radius': -1}, {'values': [0], 'tail': 'invalid'},
                        {'values': [0], 'threshold': float('inf')}):
            with self.subTest(options=options), self.assertRaises(ValueError):
                bound(**options)

    def test_radius_rounding_monotonicity_and_frozen_family_coverage(self):
        from decimal import Decimal, localcontext
        from fractions import Fraction as F

        previous = math.inf
        for n in (1, 8, 32, 128, 512, 8192):
            radius = dkw_w1_radius(n, (-1, 1), beta=F(1, 20), comparisons=6)
            with localcontext() as context:
                context.prec = 100
                reference = 2 * min(Decimal(1), (Decimal(240).ln() / (2 * n)).sqrt())
                self.assertGreaterEqual(Decimal.from_float(radius), reference)
                self.assertLessEqual(radius, math.nextafter(float(reference), math.inf))
            self.assertLessEqual(radius, previous)
            previous = radius
            self.assertGreaterEqual(radius, dkw_w1_radius(n, (-1, 1), beta=F(1, 20), comparisons=1))
        # Enumerate the ENTIRE binomial sample-count distribution, not a noisy
        # simulation. For Bernoulli(1/2), W1 = |k/n - 1/2|. Independent policies
        # let us compute simultaneous coverage exactly, including post-selection.
        for n in (6, 20, 50):
            radius = F(dkw_w1_radius(n, (0, 1), beta=F(1, 20), comparisons=3))
            covered = sum(F(math.comb(n, k), 2 ** n) for k in range(n + 1)
                          if abs(F(k, n) - F(1, 2)) <= radius)
            self.assertGreaterEqual(covered ** 3, F(19, 20))
        self.assertEqual(dkw_w1_radius(1, (0, 0), beta=0.05, comparisons=1), 0)
        for field, bad_values in (('sample_count', (0, -1, True, 1.5)),
                                  ('comparisons', (0, True, 1.5)), ('beta', (0, 1, -1, float('nan')))):
            for value in bad_values:
                options = dict(sample_count=10, support=(0, 1), beta=0.05, comparisons=1)
                options[field] = value
                with self.subTest(options=options), self.assertRaises(ValueError):
                    dkw_w1_radius(**options)


class RuleDROCalibrationTest(unittest.TestCase):
    def test_holdout_never_reselects_and_uses_separate_units_and_budget(self):
        from copy import deepcopy
        contract, data = self.example()
        contract['holdout_beta'] = 0.01
        contract['strata']['all']['holdout'] = ['held-' + u for u in contract['strata']['all']['calibration']]
        data['contract_identity'] = contract_identity(contract)
        selection = calibrate(contract, data)
        self.assertEqual(selection['strata']['all']['selected_policy'], 'candidate')
        holdout = deepcopy(data)
        for row in holdout['records']:
            row['unit'] = 'held-' + row['unit']
            if row['policy'] == 'candidate':
                row['metrics']['gain'] = -0.8
        with self.assertRaises(ValueError):
            calibrate(contract, holdout)
        scored = calibrate(contract, holdout, frozen_selection=selection)
        self.assertEqual(scored['evaluation_phase'], 'holdout')
        self.assertEqual(scored['beta'], 0.01)
        self.assertEqual(scored['strata']['all']['selected_policy'], 'candidate')
        self.assertFalse(scored['strata']['all']['selected_risk_feasible'])
        with self.assertRaises(ValueError):
            calibrate(contract, holdout, frozen_selection=scored)

    def test_ambiguity_set_is_frozen_and_defaults_to_previous_w1(self):
        contract, data = self.example()
        contract['metrics']['planning'].update(support=[0, 60000], threshold=100, risk_limit=0.2)
        data['contract_identity'] = contract_identity(contract)
        first = calibrate(contract, data)
        self.assertEqual(first['ambiguity_set'], 'wasserstein')
        self.assertEqual(first['strata']['all']['decision'], 'no_risk_feasible_fallback')
        contract['ambiguity_set'] = 'dkw_cdf'
        with self.assertRaisesRegex(ValueError, 'frozen contract'):
            calibrate(contract, data)
        data['contract_identity'] = contract_identity(contract)
        second = calibrate(contract, data)
        self.assertEqual(second['ambiguity_set'], 'dkw_cdf')
        self.assertEqual(second['strata']['all']['selected_policy'], 'candidate')
        for policy in contract['policies']:
            for name in contract['metrics']:
                old = first['strata']['all']['policies'][policy]['bounds'][name]
                new = second['strata']['all']['policies'][policy]['bounds'][name]
                self.assertLessEqual(new['violation_upper'], old['violation_upper'])
        contract['ambiguity_set'] = 'unknown'
        with self.assertRaisesRegex(ValueError, 'ambiguity set'):
            validate_contract(contract)

    def test_a_priori_sample_budget_is_minimal_and_never_exceeds_cap(self):
        for target in (0.01, 0.05, 0.1, 0.5, 2):
            for cap in (1, 100, 100000):
                report = sample_budget((-1, 1), target_radius=target, beta=0.05, comparisons=4, max_units=cap)
                count = report['required_units']
                if count is None:
                    self.assertGreater(report['radius_at_cap'], target)
                else:
                    self.assertLessEqual(count, cap)
                    self.assertLessEqual(report['radius_at_required_units'], target)
                    if count > 1:
                        self.assertGreater(dkw_w1_radius(count-1, (-1, 1), beta=0.05, comparisons=4), target)
        for target, cap in ((0, 10), (-1, 10), (float('nan'), 10), (1, 0), (1, True)):
            with self.assertRaises(ValueError):
                sample_budget((0, 1), target_radius=target, beta=0.05, comparisons=1, max_units=cap)

    def test_collection_binds_actual_inputs_and_protocol_before_sampling(self):
        from copy import deepcopy
        from ml_orca.collect.run_workload_comparison import collection_descriptor
        contract, _ = self.example()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'schema.sql').write_text('CREATE TABLE t(a int);')
            query = root / 'q.sql'
            query.write_text('SELECT * FROM t;')
            policies = {}
            for arm in ('off', 'cbo'):
                policies[arm] = root / f'{arm}.policy'
                policies[arm].write_text(f'policy {arm}')
            args = SimpleNamespace(workload_dir=root, stats_experiment=[], profile_policies=policies,
                                   artifact_start={'binary': {'size': 1, 'crc32': 'abc'}}, timeout=60,
                                   jobs=1, timing_repeats=2, timing_warmups=1, timing_seed=7,
                                   profile_rule='0'*16, profile_effect='preserves_join_graph', postgres_oracle=True)
            actual = collection_descriptor(args, {'': [query]}, ['xform'])
            contract['baseline'] = 'off'
            contract['environment_identity'], contract['policies'] = actual['environment_identity'], actual['policies']
            contract['collection_units'] = {unit: contract_identity(actual)
                for split in contract['strata'].values() for ids in split.values() for unit in ids}
            receipt = bind_collection(contract, 'u0', actual)
            self.assertEqual(receipt['phase'], 'calibration')
            self.assertEqual(bind_collection(contract, 'holdout', actual)['phase'], 'holdout')
            for field in ('environment_identity', 'policies', 'inputs', 'protocol'):
                changed = deepcopy(actual)
                changed[field] = 'different'
                with self.subTest(field=field), self.assertRaises(ValueError):
                    bind_collection(contract, 'u0', changed)
            with self.assertRaises(ValueError):
                bind_collection(contract, 'unassigned-unit', actual)
            args.timing_repeats += 1
            changed = collection_descriptor(args, {'': [query]}, ['xform'])
            with self.assertRaises(ValueError):
                bind_collection(contract, 'u0', changed)
            query.write_text('SELECT 2;')
            self.assertNotEqual(actual['inputs'], collection_descriptor(args, {'': [query]}, ['xform'])['inputs'])

    @staticmethod
    def example():
        # Synthetic bounded outcomes only; these are not actual timing claims.
        contract = {'version': 1, 'epoch': 'synthetic', 'placement': 'cbo',
                    'incomplete_units': 'reject_epoch', 'environment_identity': 'fixture-v1',
                    'population': 'synthetic point masses', 'independent_unit': 'independent draw',
                    'sampling': 'iid_units_fixed_n', 'sampling_justification': 'constant independent draws',
                    'aggregation': 'one bounded observation per unit',
                    'support_justification': 'defined synthetic generator support',
                    'beta': 0.05, 'policies': {'base': 'base-snapshot', 'candidate': 'candidate-snapshot'},
                    'baseline': 'base', 'objective': 'gain',
                    'strata': {'all': {'calibration': [f'u{i}' for i in range(128)], 'holdout': ['holdout']}},
                    'metrics': {'gain': {'support': [-1, 1], 'tail': 'below', 'threshold': -0.1,
                                         'risk_limit': 0.5, 'definition': 'synthetic relative gain'},
                                'planning': {'support': [0, 2], 'tail': 'above', 'threshold': 2,
                                             'risk_limit': 0.1, 'definition': 'synthetic bounded planning'}}}
        records = [{'stratum': 'all', 'unit': unit, 'policy': policy, 'status': 'ok',
                    'semantic_valid': True, 'environment_identity': 'fixture-v1', 'policy_identity': snapshot,
                    'metrics': {'gain': 0 if policy == 'base' else 0.8, 'planning': 1}}
                   for unit in contract['strata']['all']['calibration']
                   for policy, snapshot in contract['policies'].items()]
        return contract, {'contract_identity': contract_identity(contract), 'records': records}

    def test_finite_selection_baseline_identity_and_absolute_risk(self):
        contract, data = self.example()
        result = calibrate(contract, data)
        self.assertEqual(result['comparisons'], 4)
        self.assertEqual(result['strata']['all']['selected_policy'], 'candidate')
        baseline = result['strata']['all']['policies']['base']['bounds']['gain']
        self.assertEqual((baseline['radius'], baseline['mean_lower'], baseline['violation_upper']), (0, 0, 0))
        self.assertEqual(result['strata']['all']['policies']['candidate']['bounds']['gain']['sample_count'], 128)
        contract['metrics']['gain']['risk_limit'] = 0.01
        data['contract_identity'] = contract_identity(contract)
        self.assertEqual(calibrate(contract, data)['strata']['all']['decision'], 'retain_baseline')
        contract['metrics']['planning']['threshold'] = 0
        data['contract_identity'] = contract_identity(contract)
        report = calibrate(contract, data)['strata']['all']
        self.assertIsNone(report['selected_policy'])
        self.assertEqual(report['decision'], 'no_risk_feasible_fallback')

    def test_rejects_missing_repeated_failed_leaked_or_changed_units(self):
        from copy import deepcopy
        contract, original = self.example()
        mutations = [lambda d: d['records'].pop(),
                     lambda d: d['records'].append(deepcopy(d['records'][0])),
                     lambda d: d.update(contract_identity='changed'),
                     *(lambda d, k=k, v=v: d['records'][0].update({k: v}) for k, v in (
                         ('unit', 'holdout'), ('status', 'timeout'), ('semantic_valid', False),
                         ('environment_identity', 'other-build'), ('policy_identity', 'other-policy'),
                         ('metrics', {'gain': 0}), ('metrics', {'gain': 0.1, 'planning': 1}),
                         ('metrics', {'gain': 0, 'planning': 3}),
                         ('metrics', {'gain': 0, 'planning': float('nan')})))]
        for index, change in enumerate(mutations):
            data = deepcopy(original)
            change(data)
            with self.subTest(index=index), self.assertRaises(ValueError):
                calibrate(contract, data)
        contract['strata']['all']['holdout'] = ['u0']
        with self.assertRaisesRegex(ValueError, 'overlap'):
            validate_contract(contract)

    def test_prospective_calibration_requires_matching_unchanged_input_receipt(self):
        contract, data = self.example()
        contract['collection_units'] = {unit: 'descriptor' for split in contract['strata'].values()
                                        for ids in split.values() for unit in ids}
        data['contract_identity'] = contract_identity(contract)
        with self.assertRaisesRegex(ValueError, 'acquisition binding'):
            calibrate(contract, data)
        for row in data['records']:
            row.update(acquisition_identity='descriptor', input_endpoints_equal=True)
        self.assertEqual(calibrate(contract, data)['strata']['all']['selected_policy'], 'candidate')
        data['records'][0]['input_endpoints_equal'] = False
        with self.assertRaisesRegex(ValueError, 'acquisition binding'):
            calibrate(contract, data)

    def test_dro_collector_options_require_cbo_timing_and_oracle(self):
        base = ['runner', '--pg-config', 'pg_config', '--audit-bin', 'audit']
        valid = ['--dro-describe', '--profile-rule', '0'*16, '--profile-cbo-only',
                 '--timing-repeats', '1', '--postgres-oracle']
        with patch.object(sys, 'argv', base + valid):
            self.assertTrue(parse_workload_args().dro_describe)
        cases = [['--dro-unit', 'unit'], ['--dro-contract', 'contract'],
                 [v for v in valid if v != '--postgres-oracle'],
                 valid + ['--dro-contract', 'contract', '--dro-unit', 'unit']]
        for options in cases:
            with patch.object(sys, 'argv', base + options), patch('sys.stderr'), self.assertRaises(SystemExit):
                parse_workload_args()

    def test_freeze_and_calibrate_cli_never_overwrite(self):
        contract, data = self.example()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source, frozen, observations, result = [root / name for name in ('input', 'contract', 'data', 'result')]
            source.write_text(json.dumps(contract))
            observations.write_text(json.dumps(data))
            tool = [sys.executable, str(SCRIPT_DIR.parents[1] / 'tools/ml-orca/ml_orca'), 'calibrate-dro']
            freeze = [*tool, 'freeze', str(source), '--output', str(frozen)]
            self.assertEqual(subprocess.run(freeze, capture_output=True).returncode, 0)
            saved = frozen.read_bytes()
            self.assertNotEqual(subprocess.run(freeze, capture_output=True).returncode, 0)
            self.assertEqual(frozen.read_bytes(), saved)
            process = subprocess.run([*tool, 'calibrate', str(frozen), str(observations),
                                      '--output', str(result)], capture_output=True, text=True)
            self.assertEqual(process.returncode, 0, process.stderr)
            self.assertEqual(json.loads(result.read_text())['strata']['all']['selected_policy'], 'candidate')

    @staticmethod
    def timing_example():
        from copy import deepcopy
        run = {'plan_rc': 0, 'rows_rc': 0, 'optimizer': 'pg_orca', 'rows_hash': 'same'}
        artifacts = {'binary': {'crc32': 'abc', 'size': 1}}
        samples = [{'sequence': seq, 'phase': phase, 'block': block, 'scenario': scenario, 'arm': arm,
                    'status': 'ok', 'returncode': 0, 'optimizer': 'pg_orca', 'diagnostic_plan_matches': True,
                    'comparison_exclusions': [], 'execution_ms': 1, 'planning_ms': 2}
                   for seq, (phase, block, scenario, arm) in enumerate(timing_schedule(1, 2, 1, 7, ('off', 'cbo')))]
        comparison = {'query': 'synthetic', 'postgres_oracle': {**run, 'valid': True},
                      'artifact_provenance': {'before_server_start': artifacts, 'after_query': deepcopy(artifacts)},
                      'rule_profile': {'scenarios': [{'stats_experiment': None, 'arms': {'off': run, 'cbo': run}}],
                                       'timing': {'source': 'untraced_explain_analyze',
                                                  'design': 'randomized_complete_blocks', 'arms': ['off', 'cbo'],
                                                  'repeats': 2, 'warmups': 1, 'seed': 7, 'samples': samples}}}
        return comparison

    def test_historical_schedule_audit_is_not_a_calibration_certificate(self):
        comparison = self.timing_example()
        samples = comparison['rule_profile']['timing']['samples']
        report = audit_timing_input(comparison)
        self.assertEqual(report['measurement_exclusions'], [])
        self.assertEqual(report['observed_runs'], 6)
        self.assertFalse(report['population_calibration_eligible'])
        samples[-1]['status'] = 'plan_timeout'
        self.assertIn('failed_or_incomparable_timing_sample', audit_timing_input(comparison)['measurement_exclusions'])
        samples.pop()
        self.assertIn('incomplete_or_modified_randomized_schedule', audit_timing_input(comparison)['measurement_exclusions'])

    def test_bound_timing_aggregation_preserves_unit_size_caps_and_failures(self):
        comparison = self.timing_example()
        contract, _ = self.example()
        contract.update(sampling='acquisition_smoke_test', baseline='cbo',
                        strata={'all': {'calibration': ['u0'], 'holdout': ['held']}})
        contract['measurement'] = {'kind': 'paired_capped_timing_mean_v1', 'scenario': 0,
                                   'execution_floor_ms': 0.001, 'execution_cap_ms': 60,
                                   'gain_clip': 1, 'planning_cap_ms': 2}
        contract['metrics']['planning_ms'] = contract['metrics'].pop('planning')
        comparison.update(workload='synthetic', query_crc32='sql-crc')
        profile = comparison['rule_profile']
        profile.update(policy_snapshots={'off': 'off policy', 'cbo': 'cbo policy'},
                       background_policy='engine_defaults_not_policy_file')
        contract['policies'] = {arm: contract_identity({'policy': text, 'background': profile['background_policy']})
                                for arm, text in profile['policy_snapshots'].items()}
        contract['environment_identity'] = contract_identity(comparison['artifact_provenance']['before_server_start'])
        acquisition = {'policies': contract['policies'], 'environment_identity': contract['environment_identity'],
                       'workload': 'synthetic', 'inputs': {'query': {'crc32': 'sql-crc'}},
                       'protocol': {'timing_repeats': 2, 'timing_warmups': 1, 'timing_seed': 7, 'timeout': 60}}
        contract['collection_units'] = {unit: contract_identity(acquisition) for unit in ('u0', 'held')}
        comparison['dro_collection'] = {**bind_collection(contract, 'u0', acquisition), 'input_endpoints_equal': True}
        samples = profile['timing']['samples']
        for sample in samples:
            sample['timeout_ms'] = 60000
            sample['execution_ms'] = 4 if (sample['arm'] == 'off') == (sample['block'] == 0) else 1
            sample['planning_ms'] = 4 if sample['block'] == 0 else 1
        rows = timing_records(contract, comparison)
        self.assertEqual(len(rows), 2)  # Two policies, not four independent observations.
        self.assertTrue(all(row['metrics'] == {'gain': 0, 'planning_ms': 1.5} for row in rows))
        with self.assertRaisesRegex(ValueError, 'smoke tests'):
            calibrate(contract, {'contract_identity': contract_identity(contract), 'records': rows})
        comparison['query_crc32'] = 'different-sql'
        with self.assertRaisesRegex(ValueError, 'differs from receipt'):
            timing_records(contract, comparison)
        comparison['query_crc32'] = 'sql-crc'
        for sample in samples:
            sample['execution_ms'] = 0 if sample['arm'] == 'off' else 100000
        capped = {row['policy']: row['metrics'] for row in timing_records(contract, comparison)}
        self.assertEqual(capped['off']['gain'], 1)
        self.assertEqual(capped['cbo']['gain'], 0)
        # The total-time objective is frozen in the contract, never inferred
        # from which endpoint happens to improve after measurement.
        for sample in samples:
            sample['execution_ms'] = 1
            sample['planning_ms'] = 1 if sample['arm'] == 'off' else 2
        self.assertEqual(timing_records(contract, comparison)[0]['metrics']['gain'], 0)
        contract['measurement']['gain_time'] = 'planning_execution'
        with self.assertRaisesRegex(ValueError, 'receipt'):
            timing_records(contract, comparison)
        comparison['dro_collection'] = {**bind_collection(contract, 'u0', acquisition), 'input_endpoints_equal': True}
        total = {row['policy']: row['metrics'] for row in timing_records(contract, comparison)}
        self.assertAlmostEqual(total['off']['gain'], math.log(3 / 2))
        self.assertEqual(total['cbo']['gain'], 0)
        contract['measurement']['gain_time'] = 'client_wall'
        with self.assertRaisesRegex(ValueError, 'unsupported timing'):
            validate_contract(contract)
        contract['measurement']['gain_time'] = 'planning_execution'
        samples[0]['status'] = 'plan_timeout'  # Failed warmup invalidates both paired rows.
        rows = timing_records(contract, comparison)
        self.assertTrue(all(row['status'] == 'invalid' and row['metrics'] == {} for row in rows))
        samples.pop()
        self.assertTrue(all(row['status'] == 'invalid' for row in timing_records(contract, comparison)))
        contract['metrics']['gain']['support'] = [-0.5, 0.5]
        with self.assertRaisesRegex(ValueError, 'supports must match'):
            validate_contract(contract)


if __name__ == "__main__":
    unittest.main()
