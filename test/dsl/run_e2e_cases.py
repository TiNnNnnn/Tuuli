#!/usr/bin/env python3
"""Run SQL cases and compare normalized actual output with golden files."""

from __future__ import annotations

from native_routes import canonical, capture_config, draft_routes, match_routes, read_records, source_binding_matches
from native_checks import check_native_routes
from replacement_contract import (validate_replacement_matrix, XFORM_RE, REPLACEMENT_STATES, PROVENANCE_SOURCES)

import argparse
from collections import Counter
from itertools import combinations
import difflib
import fnmatch
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile


REPLACEMENT_XFORMS = (
    "CXformSelect2Apply, CXformProject2Apply, CXformSubquery2CorrelatedApply"
)
JOIN_RE = re.compile(
    r"^\s*(?:->\s*)?(?:(?:(?:Hash|Merge)(?:\s+(?:Left|Right|Full|Semi|Anti))?\s+Join)"
    r"|(?:Nested Loop(?:\s+(?:Left|Right|Full|Semi|Anti)\s+Join)?))",
    re.MULTILINE,
)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--psql", required=True)
    parser.add_argument("--host", required=True)
    parser.add_argument("--port", required=True)
    parser.add_argument("--sql-dir", type=pathlib.Path, required=True)
    parser.add_argument("--expect-dir", type=pathlib.Path, required=True)
    parser.add_argument("--policy-dir", type=pathlib.Path, required=True)
    parser.add_argument("--result-dir", type=pathlib.Path, required=True)
    parser.add_argument("--diff-dir", type=pathlib.Path, required=True)
    parser.add_argument("--artifact-dir", type=pathlib.Path, required=True)
    parser.add_argument("--cases")
    native = parser.add_mutually_exclusive_group()
    native.add_argument("--draft-native-route", type=int, metavar="N")
    native.add_argument("--capture-native-instances", action="store_true")
    native.add_argument("--check-native-instances", action="store_true",
                        help="Kernel-check each expected source route and constructed target (requires RuleSolver/Rocq)")
    parser.add_argument("--disable-xform", action="append", default=[])
    parser.add_argument("--disable-semantic-xforms", type=pathlib.Path,
                        help="Disable semantic rewrites from this build's coverage.json; retain execution preparation")
    return parser.parse_args()


def semantic_xforms_from_audit(runtime: dict[str, object]) -> list[str]:
    if not isinstance(runtime, dict):
        raise ValueError("expected runtime xform audit object")
    entries = runtime.get("xforms", [])
    categories = {"semantic_rewrite", "join_enumeration", "implementation_property"}
    if runtime.get("schema_version") != 2 or not isinstance(entries, list) or not entries:
        raise ValueError("expected nonempty runtime xform audit schema 2")
    names = set()
    semantic = []
    for entry in entries:
        name = entry.get("name") if isinstance(entry, dict) else None
        if (not isinstance(name, str) or not XFORM_RE.fullmatch(name)
                or name in names or entry.get("category") not in categories):
            raise ValueError("invalid, duplicate or unclassified runtime xform")
        names.add(name)
        if entry["category"] == "semantic_rewrite":
            semantic.append(name)
    totals = runtime.get("totals", {})
    if (not isinstance(totals, dict) or not semantic
            or totals.get("native_exploration_xforms") != len(entries)
            or totals.get("semantic_rewrite_xforms") != len(semantic)):
        raise ValueError("incomplete runtime xform audit")
    return sorted(semantic)


def validate_execution_trace(output: str, disabled: list[str]) -> None:
    if "Optimizer: pg_orca" not in output or "Falling back to Postgres" in output:
        raise ValueError("execution baseline requires an ORCA plan, not fallback")
    fired = [name for name in disabled if f"Xform: {name}\n" in output]
    if fired:
        raise ValueError(f"disabled xforms fired: {fired}")


def psql_command(args: argparse.Namespace, tuples_only: bool = False) -> list[str]:
    command = [
        args.psql,
        "-X",
        "-v",
        "ON_ERROR_STOP=1",
        "-h",
        args.host,
        "-p",
        args.port,
        "-d",
        "postgres",
        "-q",
    ]
    if tuples_only:
        command.append("-At")
    return command


def run_sql(args: argparse.Namespace, sql: str, tuples_only: bool = False,
            error_sqlstate: str | None = None) -> str:
    if error_sqlstate is not None and not re.fullmatch(r"[0-9A-Z]{5}", error_sqlstate):
        raise ValueError("error_sqlstate must be a five-character SQLSTATE")
    error_options = ["-v", "VERBOSITY=sqlstate"] if error_sqlstate else []
    process = subprocess.run(
        [*psql_command(args, tuples_only), *error_options, "-c",
         ("SET pg_orca.use_rule_catalog=off;" if getattr(args, "file_only", False) else "") + sql],
        check=False,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE if tuples_only else subprocess.STDOUT,
        timeout=60,
    )
    diagnostics = (process.stderr or "") if tuples_only else process.stdout
    output = process.stdout + (process.stderr or "")
    if "Failed assertion:" in diagnostics:
        raise RuntimeError(output.rstrip())
    if error_sqlstate is not None:
        if process.returncode != 0 and re.search(
            rf"^ERROR:\s+{error_sqlstate}\s*$", output, re.MULTILINE
        ):
            return f"SQLSTATE {error_sqlstate}"
        raise RuntimeError(f"Expected SQLSTATE {error_sqlstate}, got:\n{output}")
    if process.returncode != 0:
        raise RuntimeError(output.rstrip())
    # COPY CSV represents a single-column NULL row as a bare newline. Keep
    # every row terminator until splitlines(), including trailing NULL rows.
    return process.stdout if tuples_only else process.stdout.rstrip("\n")


def native_setting(enabled: bool) -> str:
    value = "" if enabled else REPLACEMENT_XFORMS
    return f"SET pg_orca.dsl_only_xforms='{value}';"


def disabled_xform_settings(
    expected: dict[str, object], extra_xforms: list[str] | None = None
) -> str:
    statements = []
    xforms = dict.fromkeys([*expected.get("disable_xforms", []), *(extra_xforms or [])])
    for xform in xforms:
        if not isinstance(xform, str) or not re.fullmatch(r"[A-Za-z0-9_]+", xform):
            raise ValueError(f"invalid xform name: {xform!r}")
        # Unknown names return text, not SQL errors; require actual disabling.
        # DO also keeps the acknowledgment out of COPY output.
        statements.append(
            f"DO $dsl$ BEGIN IF disable_xform('{xform}') IS DISTINCT FROM "
            f"'{xform} is disabled' THEN RAISE EXCEPTION "
            f"'failed to disable xform: {xform}'; END IF; END $dsl$;"
        )
    return "\n".join(statements)




def bool_guc_setting(name: str, value: object, fallback: bool) -> str:
    if value == "default":
        return f"RESET {name};"
    enabled = fallback if value is None else bool(value)
    return f"SET {name}={'on' if enabled else 'off'};"


def cte_inlining_bound_setting(state: dict[str, object]) -> str:
    bound = state.get("cte_inlining_bound")
    if bound is None:
        return ""
    if type(bound) is not int or not 0 <= bound <= 2147483647:
        raise ValueError("cte_inlining_bound must be a nonnegative PostgreSQL integer")
    return f"SET optimizer_cte_inlining_bound={bound};"


def policy_setting(args: argparse.Namespace, expected: dict[str, object]) -> str:
    policy = expected.get("policy")
    if policy is None:
        return "RESET pg_orca.dsl_rule_policy_path;"
    if not isinstance(policy, str) or pathlib.Path(policy).name != policy:
        raise ValueError(f"invalid policy fixture name: {policy!r}")
    path = (getattr(args, "subset_policy_dir", args.policy_dir) / policy).resolve()
    if not path.is_file():
        raise ValueError(f"policy fixture not found: {path}")
    escaped = str(path).replace("'", "''")
    return f"SET pg_orca.dsl_rule_policy_path='{escaped}';"


def experiment_setting(args: argparse.Namespace, expected: dict[str, object], config=None) -> str:
    experiment = expected.get("stats_experiment")
    if config is None and experiment is None and "rule_source_routes" in expected:
        config = capture_config(expected["rule_source_routes"], trace_edges="rule_edges" in expected)
    if config is not None:
        with tempfile.NamedTemporaryFile("w", dir=args.artifact_dir, prefix="capture-",
                                         suffix=".yaml", delete=False) as fixture:
            fixture.write(config)
            path = pathlib.Path(fixture.name).resolve()
    elif experiment is None:
        return "RESET pg_orca.dsl_stats_experiment_path;"
    else:
        if not isinstance(experiment, str) or pathlib.Path(experiment).name != experiment:
            raise ValueError(f"invalid experiment fixture name: {experiment!r}")
        path = (args.policy_dir / experiment).resolve()
        if not path.is_file():
            raise ValueError(f"experiment fixture not found: {path}")
    escaped = str(path).replace("'", "''")
    return f"SET pg_orca.dsl_stats_experiment_path='{escaped}';"


def run_plan(args: argparse.Namespace, query: str, plan: dict[str, object], *, config=None) -> str:
    enabled = "on" if plan.get("dsl", True) else "off"
    trace = "on" if plan.get("trace", False) else "off"
    xform_trace = "on" if plan.get("xform_trace", plan.get("trace", False)) else "off"
    # psql already captures the complete trace. A second copy in the server
    # log can exceed the step timeout for large Memo searches.
    server_log = "SET log_min_messages=fatal;" if "on" in (trace, xform_trace) else ""
    edge_budget = int(plan.get("dphyper_edge_budget", 100000))
    pair_budget = int(plan.get("dphyper_pair_budget", 100))
    return run_sql(
        args,
        f"""
LOAD 'pg_orca';
SET pg_orca.enable_orca=on;
SET pg_orca.enable_dsl_rule={enabled};
{policy_setting(args, plan)}
{experiment_setting(args, plan, config)}
{bool_guc_setting('pg_orca.enable_assert_maxonerow', plan.get('assert_maxonerow'), False)}
{bool_guc_setting('optimizer_cte_inlining', plan.get('cte_inlining', 'default'), False)}
{cte_inlining_bound_setting(plan)}
{bool_guc_setting('pg_orca.enable_outer_join_to_inner_join', plan.get('outer_join_reduction'), True)}
{bool_guc_setting('pg_orca.enable_dphyper', plan.get('dphyper'), False)}
{bool_guc_setting('pg_orca.dphyper_shadow', plan.get('dphyper_shadow'), False)}
SET pg_orca.dphyper_edge_budget={edge_budget};
SET pg_orca.dphyper_pair_budget={pair_budget};
{native_setting(bool(plan.get('native', True)))}
{disabled_xform_settings(plan, args.disable_xform)}
{bool_guc_setting('optimizer_print_memo_after_optimization', plan.get('memo_trace'), False)}
SET optimizer_print_xform={xform_trace};
SET optimizer_print_xform_results={xform_trace};
SET pg_orca.trace_dsl_rule={trace};
{bool_guc_setting('debug_print_plan', plan.get('debug_plan'), False)}
{server_log}
SET client_min_messages=log;
EXPLAIN (COSTS OFF{', VERBOSE' if plan.get('verbose', False) else ''}{', ANALYZE, TIMING OFF, SUMMARY OFF' if plan.get('analyze', False) else ''}) {query}
""",
    )


def produced_alternative(output: str, xform: str | dict) -> bool:
    """Match an emitted alternative, optionally including its entire printed operator tree."""
    tree = None
    if isinstance(xform, dict):
        tree = xform.get("tree")
        if (set(xform) != {"xform", "tree"} or not isinstance(tree, list) or not tree
                or not all(isinstance(node, str) and re.fullmatch(r"[ |]*[+|]--C\w+", node)
                           for node in tree)):
            raise ValueError("alternative requires an xform and a nonempty operator tree")
        xform = xform["xform"]
    if not isinstance(xform, str) or not XFORM_RE.fullmatch(xform):
        raise ValueError("invalid alternative xform")
    in_xform = False
    in_alternatives = False
    candidate = None
    for line in output.splitlines():
        if candidate is not None:
            node = re.match(r"[ |]*[+|]--C\w+", line)
            if node:
                candidate.append(node.group())
                continue
            if candidate == tree:
                return True
            candidate = None
        marker = 'TRACE,"Xform: '
        if marker in line:
            traced_xform = line.split(marker, 1)[1].strip()
            in_xform = traced_xform == xform
            in_alternatives = False
            continue
        if in_xform and line.startswith("Alternatives:"):
            in_alternatives = True
        elif in_xform and in_alternatives:
            if not re.fullmatch(r"\d+:\s*", line):
                in_alternatives = False
            elif tree is None:
                return True
            else:
                candidate = []
    return candidate is not None and candidate == tree


def memo_provenance(output: str) -> list[dict[str, object]]:
    records = []
    for line in output.splitlines():
        marker = 'DSL_TRACE {"kind":"memo_alternative"'
        if marker not in line:
            continue
        record = json.loads(line.split("DSL_TRACE ", 1)[1])
        if record.get("kind") == "memo_alternative":
            records.append(record)
    return records


def actual_plan(expected: dict[str, object], output: str, *, required_hashes=()) -> dict[str, object]:
    if required_hashes or expected.keys() & {"rule_edges", "plan_slice", "source_binding_matches", "rule_source_routes",
                          "rule_binding_matches", "memo_frame_columns", "memo_root_frame"}:
        records = read_records(output)
    if required_hashes:
        if "Falling back to Postgres" in output or "Optimizer: pg_orca" not in output:
            raise ValueError("replacement must produce an ORCA plan")
        applied = {r.get("rule_hash") for r in records
                   if r.get("kind") == "application" and r.get("status") == "applied"}
        missing = set(required_hashes) - applied
        if missing:
            raise ValueError(f"replacement did not apply declared rules: {', '.join(sorted(missing))}")
    matched, captures = [], []
    if "rule_source_routes" in expected:
        matched, captures = match_routes(records, expected["rule_source_routes"],
                                         grouped_presence=expected.get("native_grouped_presence", False))
    actual = {
        key: expected[key]
        for key in (
            "name", "dsl", "xform_trace", "memo_trace", "dphyper", "dphyper_edge_budget",
            "dphyper_pair_budget", "dphyper_shadow", "native", "trace", "verbose", "analyze", "debug_plan",
            "disable_xforms", "policy", "stats_experiment", "assert_maxonerow", "cte_inlining", "cte_inlining_bound", "outer_join_reduction", "native_observation",
            "native_equivalence_mode", "native_environment_domain", "native_template_proof_route", "execution_observation", "native_enclosing_source_path",
            "native_grouped_presence", "native_receipt_fields"
        )
        if key in expected
    }
    if "contains" in expected:
        actual["contains"] = [text for text in expected["contains"] if text in output]
    if "not_contains" in expected:
        actual["not_contains"] = [
            text for text in expected["not_contains"] if text not in output
        ]
    if "rule_edges" in expected:
        patterns = expected["rule_edges"]
        if not isinstance(patterns, list) or any(
            not isinstance(edge, dict) or not {"src_rule", "dst_rule"} <= edge.keys()
            for edge in patterns
        ):
            raise ValueError("rule_edges requires source/destination rule patterns")
        edges = [row for row in records if row.get("kind") == "rule_edge"]
        if any("to_captured_candidate" in p for p in patterns):
            destinations = {(o["rule_hash"], o["candidate_sequence"]) for o in captures}
            producers = {(r.get("rule_hash"), r.get("sequence")) for r in records
                         if r.get("kind") == "rule_candidate" and r.get("status") == "ready_cbo"}
            edges = [dict(e, to_captured_candidate=
                          (e["src_rule"], e.get("src_candidate_sequence")) in producers and
                          (e["dst_rule"], e.get("dst_candidate_sequence")) in destinations)
                     for e in edges]
        actual["rule_edges"] = [pattern for pattern in patterns if any(
            all(key in edge and edge[key] == value for key, value in pattern.items())
            for edge in edges
        )]
    if "alternative" in expected:
        actual["alternative"] = [
            xform
            for xform in expected["alternative"]
            if produced_alternative(output, xform)
        ]
    if "no_alternative" in expected:
        actual["no_alternative"] = [
            xform for xform in expected["no_alternative"]
            if not produced_alternative(output, xform)
        ]
    if "joins" in expected:
        actual["joins"] = len(JOIN_RE.findall(output))
    if "plan_slice" in expected or "source_binding_matches" in expected:
        contexts = [row["value"]["input_context"] for row in records
                    if row.get("kind") == "candidate_context" and row.get("field") == "query_input_context"]
        if len(contexts) != 1:
            raise ValueError("plan-slice check requires exactly one complete query input context")
        sliced = contexts[0].get("plan_slice")
        if "plan_slice" in expected:
            actual["plan_slice"] = sliced
        if "source_binding_matches" in expected:
            if not isinstance(sliced, dict) or sliced.get("status") != "ok":
                raise ValueError("source binding checks require a successful plan slice")
            actual["source_binding_matches"] = source_binding_matches(
                sliced.get("source_bindings"), expected["source_binding_matches"])
    if "rule_source_routes" in expected:
        actual["rule_source_routes"] = matched
    if "rule_binding_matches" in expected:
        patterns = expected["rule_binding_matches"]
        if not isinstance(patterns, list) or any(not isinstance(p, dict)
                or not isinstance(p.get("rule_hash"), str) or not p["rule_hash"]
                or not isinstance(p.get("symbols"), list) for p in patterns):
            raise ValueError("rule binding checks require a rule identity and symbol patterns")
        for pattern in patterns:
            if "root_operators" in pattern and (not isinstance(pattern["root_operators"], dict)
                    or not pattern["root_operators"] or any(not isinstance(op, str)
                        for op in pattern["root_operators"].values())):
                raise ValueError("root_operators requires plan paths and operator names")
            source_binding_matches({"scope": "matched_source_symbols", "symbols": []}, pattern["symbols"])
        contexts = []
        for event in records:
            context = event.get("binding_context")
            if (event.get("kind") != "rule_candidate" or not isinstance(context, dict)
                    or "source_bindings" not in context):
                continue
            if context.get("rule_hash") != event.get("rule_hash"):
                raise ValueError("source bindings belong to another rule")
            source_binding_matches(context["source_bindings"], [])
            if "root_before_replacement" in context:
                if event.get("status") != "applied_rbo" or event.get("placement") != "rbo":
                    raise ValueError("pre-replacement root belongs to an applied RBO occurrence")
                root = context["root_before_replacement"]
                if isinstance(root, dict) and root.get("complete") is True:
                    context = dict(context, root_operators={
                        n["path"]: n["orca_operator"] for n in root["nodes"]})
            contexts.append(context)
        # All requested captures must come from ONE occurrence, not the union
        # of multiple matches of the same rule in different Memo contexts.
        actual["rule_binding_matches"] = [p for p in patterns if any(
            c["rule_hash"] == p["rule_hash"] and
            ("root_operators" not in p or all(
                c.get("root_operators", {}).get(path) == op for path, op in p["root_operators"].items())) and
            c["source_bindings"].get("complete") is True and
            source_binding_matches(c["source_bindings"], p["symbols"]) == p["symbols"]
            for c in contexts)]
    if "memo_frame_columns" in expected or "memo_root_frame" in expected:
        from memo_scope import memo_frame_columns
        if "memo_frame_columns" in expected:
            requested = expected["memo_frame_columns"]
            if not isinstance(requested, dict) or not requested:
                raise ValueError("memo_frame_columns requires at least one rule identity")
            actual["memo_frame_columns"] = {rule: memo_frame_columns(records, rule) for rule in requested}
        if "memo_root_frame" in expected:
            requested = expected["memo_root_frame"]
            if not isinstance(requested, list) or not requested or not all(isinstance(rule, str) for rule in requested):
                raise ValueError("memo_root_frame requires rule identities")
            for rule in requested:
                memo_frame_columns(records, rule, require_root_frame=True)
            actual["memo_root_frame"] = requested
    if "provenance" in expected:
        records = memo_provenance(output)
        sources = {record.get("source") for record in records}
        origins = {record.get("origin") for record in records}
        contract = expected["provenance"]
        actual["provenance"] = {
            "required_sources": [
                source
                for source in contract.get("required_sources", [])
                if source in sources
            ],
            "required_origins": [
                origin
                for origin in contract.get("required_origins", [])
                if origin in origins
            ],
            "forbidden_origins": [
                origin
                for origin in contract.get("forbidden_origins", [])
                if origin not in origins
            ],
        }
    return actual


def run_orca_rows(
    args: argparse.Namespace,
    query: str,
    expected: dict[str, object],
) -> str:
    query = query.rstrip().removesuffix(";")
    return run_sql(
        args,
        f"""
LOAD 'pg_orca';
SET pg_orca.enable_orca=on;
SET pg_orca.enable_dsl_rule={'on' if expected.get('dsl', True) else 'off'};
{policy_setting(args, expected)}
{experiment_setting(args, expected)}
{bool_guc_setting('pg_orca.enable_assert_maxonerow', expected.get('assert_maxonerow'), False)}
{bool_guc_setting('optimizer_cte_inlining', expected.get('cte_inlining', 'default'), False)}
{cte_inlining_bound_setting(expected)}
{bool_guc_setting('pg_orca.enable_outer_join_to_inner_join', expected.get('outer_join_reduction'), True)}
{bool_guc_setting('pg_orca.enable_dphyper', expected.get('dphyper'), False)}
{bool_guc_setting('pg_orca.dphyper_shadow', expected.get('dphyper_shadow'), False)}
SET pg_orca.dphyper_edge_budget={int(expected.get('dphyper_edge_budget', 100000))};
SET pg_orca.dphyper_pair_budget={int(expected.get('dphyper_pair_budget', 100))};
{native_setting(bool(expected.get('native', True)))}
{disabled_xform_settings(expected, args.disable_xform)}
SET client_min_messages=log;
COPY ({query}) TO STDOUT WITH (FORMAT csv);
""",
        tuples_only=True,
        error_sqlstate=expected.get("error_sqlstate"),
    )


def actual_rows(
    args: argparse.Namespace,
    query: str,
    expected: dict[str, object],
    plans: list[dict[str, object]] | None = None,
) -> dict[str, object]:
    query = query.rstrip().removesuffix(";")
    by_name = {plan["name"]: plan for plan in (plans or [])}
    plan_outputs = expected.get("plan_outputs")
    if plan_outputs is not None and (
        not isinstance(plan_outputs, dict)
        or not plan_outputs
        or any(name not in by_name or not isinstance(rows, list)
               or any(not isinstance(row, str) for row in rows)
               for name, rows in plan_outputs.items())
    ):
        raise ValueError("rows.plan_outputs requires existing plan names and CSV row lists")
    dsl_rows = run_orca_rows(args, query, expected)
    postgres_rows = run_sql(
        args,
        f"""
LOAD 'pg_orca';
SET pg_orca.enable_orca=off;
COPY ({query}) TO STDOUT WITH (FORMAT csv);
""",
        tuples_only=True,
        error_sqlstate=expected.get("error_sqlstate"),
    )
    actual = {
        key: expected[key]
        for key in (
            "dsl", "dphyper", "dphyper_shadow", "dphyper_edge_budget",
            "dphyper_pair_budget", "native", "disable_xforms", "policy",
            "assert_maxonerow", "cte_inlining", "cte_inlining_bound", "outer_join_reduction", "stats_experiment", "error_sqlstate"
        )
        if key in expected
    }
    actual["output"] = dsl_rows.splitlines()
    actual["postgres_output"] = postgres_rows.splitlines()
    if "off_output" in expected:
        actual["off_output"] = run_orca_rows(args, query, {**expected, "dsl": False}).splitlines()
    if plan_outputs is not None:
        # Execute the state itself: inheriting rows.disable_xforms would turn
        # the native/shadow baselines into another native-off execution.
        actual["plan_outputs"] = {
            name: run_orca_rows(args, query, {
                **by_name[name], **({"error_sqlstate": expected["error_sqlstate"]}
                                  if "error_sqlstate" in expected else {}),
            }).splitlines()
            for name in plan_outputs
        }
    return actual


def memo_operators(output: str) -> set[str]:
    """Use complete logical memo snapshots so a missing operator is observable."""
    operators = set()
    expressions = {}
    summaries = 0
    for line in output.splitlines():
        if 'DSL_TRACE {"kind":"memo_alternative"' in line:
            event = json.loads(line.split("DSL_TRACE ", 1)[1])
            key = (event["stage"], event["group"], event["group_expression"])
            if key in expressions:
                raise ValueError("duplicate memo expression in subset check")
            expressions[key] = event["source"].replace("+", "_")
            operators.add(event["operator"])
        elif 'DSL_TRACE {"kind":"memo_provenance_summary"' in line:
            event = json.loads(line.split("DSL_TRACE ", 1)[1])
            counts = {k: event[k] for k in ("input", "dsl", "dphyper", "dsl_dphyper", "native")}
            if (not expressions or any(key[0] != event["stage"] for key in expressions)
                    or Counter(expressions.values()) != Counter(counts)):
                raise ValueError("incomplete memo snapshot in subset check")
            summaries += 1
            expressions.clear()
    if not summaries or expressions:
        raise ValueError("missing memo summary in subset check")
    return operators


def matching_subset_trees(expectation, replacement, operators):
    """Require one DSL alternative per root with the same shape as a target native Xform."""
    check = expectation["rule_subset_check"]
    if "require_matching_tree" not in check:
        return {}
    if check["require_matching_tree"] is not True:
        raise ValueError("require_matching_tree must be true when specified")
    native = next(p for p in expectation["plans"] if p["name"] == "native")
    targets = expectation["replacement"]["xforms"]
    shapes = [a["tree"] for a in native.get("alternative", [])
              if isinstance(a, dict) and a["xform"] in targets]
    trees = {}
    for alt in replacement.get("alternative", []):
        if not isinstance(alt, dict) or not alt["xform"].startswith("CXformDSLRule_"):
            continue
        tree = alt["tree"]
        root = tree[0].removeprefix("+--")
        if root in operators and tree in shapes:
            if root in trees:
                raise ValueError("ambiguous DSL alternative for " + root)
            trees[root] = alt
    if trees.keys() != operators.keys():
        raise ValueError("subset roots need matching native and DSL alternative trees")
    return trees


def minimal_rule_sets(args, query, expectation, postgres_rows, artifact):
    """Find minimal CBO subsets for memo operators, optionally requiring a matching emitted tree."""
    check = expectation["rule_subset_check"]
    operators = check["minimal_for_operator"]
    rules = check["candidates"]
    if (not isinstance(operators, dict) or not operators or
            any(not re.fullmatch(r"CLogical[A-Za-z0-9_]+", op) for op in operators) or
            not isinstance(rules, list) or not rules or
            any(not isinstance(rule, str) or not re.fullmatch(r"[a-f0-9]{16}", rule) for rule in rules)
            or len(set(rules)) != len(rules)):
        raise ValueError("subset check requires target operators and unique DSL rule hashes")
    replacement = next(p for p in expectation["plans"] if p["name"] == "replacement")
    trees = matching_subset_trees(expectation, replacement, operators)
    plan = {**replacement, "trace": True, "xform_trace": True, "policy": "subset.policy"}
    # Subsets check trees and rows. Capture proof bindings only on the main run.
    plan.pop("rule_source_routes", None)
    row_settings = {**plan, "error_sqlstate": expectation["rows"].get("error_sqlstate")}
    minima = {op: [] for op in operators}
    observations = []
    with tempfile.TemporaryDirectory(dir=args.artifact_dir) as directory:
        directory = pathlib.Path(directory)
        subset_args = argparse.Namespace(**vars(args), subset_policy_dir=directory)
        for size in range(len(rules) + 1):
            for subset in combinations(rules, size):
                (directory / "subset.policy").write_text("- rule: '*'\n  enabled: false\n" +
                    "".join(f"- rule: {rule}\n  enabled: true\n" for rule in subset))
                output = run_plan(subset_args, query, plan)
                validate_execution_trace(output, [*plan["disable_xforms"], *args.disable_xform])
                observed = memo_operators(output)
                if run_orca_rows(subset_args, query, row_settings).splitlines() != postgres_rows:
                    raise ValueError(f"subset {subset} returned different rows from PostgreSQL")
                present = sorted(op for op in minima.keys() & observed
                                 if not trees or produced_alternative(output, trees[op]))
                observations.append({"enabled": list(subset), "present": present})
                for op in present:
                    if not any(set(prior).issubset(subset) for prior in minima[op]):
                        minima[op].append(list(subset))
    artifact.write_text(canonical({"candidates": rules, "observations": observations}), encoding="utf-8")
    result = {"candidates": rules, "minimal_for_operator": minima}
    if trees:
        result["require_matching_tree"] = True
    return result


def draft_replacement(args, query, plans, route):
    """Resolve the live fingerprint, then request complete bindings for exactly that input."""
    replacements = [p for p in plans if p["name"] == "replacement"]
    if len(replacements) != 1 or "stats_experiment" in replacements[0]:
        raise ValueError("draft requires one replacement plan without an explicit experiment")
    plan = dict(replacements[0], trace=True)
    probe = ("experiment: native-route\ndiscover: false\ntrace_rule_edges: false\n"
             f"template_route: {route}\ncardinalities:\n")
    records = read_records(run_plan(args, query, plan, config=probe))
    matches = [r["route_input_context"] for r in records
               if r.get("kind") == "rule_route" and r.get("route_sequence") == route
               and isinstance(r.get("route_input_context"), dict)]
    if len(matches) != 1:
        raise ValueError(f"expected one occurrence of route {route}, found {len(matches)}")
    selector = {"route_sequence": route, "source_fingerprint": matches[0].get("template_fingerprint")}
    output = run_plan(args, query, plan, config=capture_config([selector]))
    patterns = draft_routes(read_records(output))
    if any(p[key] != value for p in patterns for key, value in selector.items()):
        raise ValueError("source changed between route discovery and binding capture")
    return {"rule_source_routes": patterns}


def selected(case_name: str, patterns: list[str]) -> bool:
    return any(fnmatch.fnmatchcase(case_name, pattern) for pattern in patterns)


def main() -> int:
    args = parse_args()
    route = getattr(args, "draft_native_route", None)
    if route is not None and route < 1:
        raise ValueError("expected a positive route sequence")
    patterns = args.cases.split(",") if args.cases else ["*"]
    sql_files = [
        path
        for path in sorted(args.sql_dir.glob("*.sql"))
        if not path.name.startswith("_") and selected(path.stem, patterns)
    ]
    args.result_dir.mkdir(parents=True, exist_ok=True)
    args.diff_dir.mkdir(parents=True, exist_ok=True)
    args.artifact_dir.mkdir(parents=True, exist_ok=True)
    if not sql_files:
        raise ValueError("no E2E cases selected")
    if args.disable_semantic_xforms:
        runtime = json.loads(args.disable_semantic_xforms.read_text(encoding="utf-8"))
        semantic = semantic_xforms_from_audit(runtime)
        args.disable_xform = sorted(set(args.disable_xform) | set(semantic))
        (args.artifact_dir / "execution-policy.json").write_text(canonical({
            "runtime_xforms": runtime["xforms"],
            "disabled_xforms": args.disable_xform,
        }), encoding="utf-8")

    failed = []
    captures = {}
    capture_native = args.check_native_instances or getattr(args, "capture_native_instances", False)
    if capture_native:
        import native_batch
        manifest = args.artifact_dir / "native-captures.json"
        manifest.unlink(missing_ok=True)
        (args.artifact_dir / "native-results.json").unlink(missing_ok=True)
    for sql_path in sql_files:
        case_name = sql_path.stem
        draft = args.artifact_dir / f"{case_name}.routes.json"
        if route is not None:
            draft.unlink(missing_ok=True)
        expect_path = args.expect_dir / f"{case_name}.expect"
        expected_text = expect_path.read_text(encoding="utf-8")
        expectation = json.loads(expected_text)
        # Identity probes are intentionally rejected by the catalog validator.
        args.file_only = expectation.get("file_only", False)
        validate_replacement_matrix(expectation)
        query = sql_path.read_text(encoding="utf-8").strip()
        actual = {
            key: expectation[key]
            for key in ("file_only", "description", "replacement")
            if key in expectation
        }
        actual["plans"] = []
        case_captures = {}

        try:
            for plan in expectation.get("plans", []):
                settings = {**plan, "xform_trace": True} if args.disable_semantic_xforms else plan
                output = run_plan(args, query, settings)
                artifact = args.artifact_dir / f"{case_name}.{plan['name']}.plan"
                artifact.write_text(output + "\n", encoding="utf-8")
                if capture_native and native_batch.requested(plan):
                    if artifact.stem in case_captures or artifact.stem in captures:
                        raise ValueError(f"duplicate native plan: {artifact.stem}")
                    case_captures[artifact.stem] = native_batch.capture(plan, output + "\n")
                if args.disable_semantic_xforms:
                    validate_execution_trace(output, args.disable_xform)
                required = (expectation.get("replacement", {}).get("dsl_rule_hashes", ())
                            if plan["name"] == "replacement" else ())
                actual["plans"].append(actual_plan(plan, output, required_hashes=required))
            if "rows" in expectation:
                actual["rows"] = actual_rows(args, query, expectation["rows"], expectation.get("plans"))
            if "rule_subset_check" in expectation:
                actual["rule_subset_check"] = minimal_rule_sets(
                    args, query, expectation, actual["rows"]["postgres_output"],
                    args.artifact_dir / f"{case_name}.rule-subsets.json")
        except subprocess.TimeoutExpired as error:
            # A slow case must fail without hiding the rest of the regression.
            actual["error"] = f"case step timed out after {error.timeout} seconds"
            partial = "\n".join(
                value.decode("utf-8", errors="replace") if isinstance(value, bytes) else value
                for value in (error.stdout, error.stderr) if value
            )
            (args.artifact_dir / f"{case_name}.timeout").write_text(
                actual["error"] + "\n" + partial, encoding="utf-8")

        actual_text = canonical(actual)
        result_path = args.result_dir / f"{case_name}.output"
        diff_path = args.diff_dir / f"{case_name}.diff"
        result_path.write_text(actual_text, encoding="utf-8")
        if "error" not in actual and actual_text == expected_text:
            if diff_path.exists():
                diff_path.unlink()
            captures.update(case_captures)
            if route is not None:
                fragment = draft_replacement(args, query, expectation["plans"], route)
                draft.write_text(canonical(fragment), encoding="utf-8")
                print(f"Draft only, review before use: {draft}")
            print(f"ok {case_name}", flush=True)
        else:
            diff = difflib.unified_diff(
                expected_text.splitlines(keepends=True),
                actual_text.splitlines(keepends=True),
                fromfile=str(expect_path),
                tofile=str(result_path),
            )
            diff_path.write_text("".join(diff), encoding="utf-8")
            failed.append(case_name)
            print(f"not ok {case_name}: {diff_path}", flush=True)

    if capture_native and not captures and not failed:
        raise ValueError("requested native checks but selected cases have no expected source routes")
    if captures:
        manifest.write_text(canonical(captures), encoding="utf-8")
        if args.check_native_instances and not native_batch.verify(
                args.artifact_dir, captures, check_native_routes, int(os.getenv("DSL_NATIVE_JOBS", "1"))):
            return 1
        if not args.check_native_instances:
            print(f"Captured {len(captures)} plans without kernel checks: {manifest}")
    if failed:
        print(f"DSL E2E failed: {len(failed)} case(s)", file=sys.stderr)
        return 1
    print(f"DSL E2E passed: {len(sql_files)} SQL/expect cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
