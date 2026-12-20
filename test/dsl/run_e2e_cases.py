#!/usr/bin/env python3
"""Run SQL cases and compare normalized actual output with golden files."""

from __future__ import annotations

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
        [*psql_command(args, tuples_only), *error_options, "-c", sql],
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


def experiment_setting(args: argparse.Namespace, expected: dict[str, object]) -> str:
    experiment = expected.get("stats_experiment")
    if experiment is None:
        return "RESET pg_orca.dsl_stats_experiment_path;"
    if (
        not isinstance(experiment, str)
        or pathlib.Path(experiment).name != experiment
    ):
        raise ValueError(f"invalid experiment fixture name: {experiment!r}")
    path = (args.policy_dir / experiment).resolve()
    if not path.is_file():
        raise ValueError(f"experiment fixture not found: {path}")
    escaped = str(path).replace("'", "''")
    return f"SET pg_orca.dsl_stats_experiment_path='{escaped}';"


def run_plan(args: argparse.Namespace, query: str, plan: dict[str, object]) -> str:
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
{experiment_setting(args, plan)}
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


def produced_alternative(output: str, xform: str) -> bool:
    in_xform = False
    in_alternatives = False
    for line in output.splitlines():
        marker = 'TRACE,"Xform: '
        if marker in line:
            traced_xform = line.split(marker, 1)[1].strip()
            in_xform = traced_xform == xform
            in_alternatives = False
            continue
        if in_xform and line.startswith("Alternatives:"):
            in_alternatives = True
        elif in_xform and in_alternatives and line.startswith("0:"):
            return True
    return False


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


def source_binding_matches(snapshot: object, patterns: object) -> list[dict[str, object]]:
    if (not isinstance(snapshot, dict) or snapshot.get("scope") != "matched_source_symbols"
            or not isinstance(snapshot.get("symbols"), list)):
        raise ValueError("missing source binding snapshot")
    bindings = snapshot["symbols"]
    if (not isinstance(patterns, list) or any(not isinstance(p, dict)
            or not isinstance(p.get("symbol"), str) for p in patterns)
            or any(not isinstance(b, dict) or not isinstance(b.get("symbol"), str)
                   for b in bindings)
            or len({b["symbol"] for b in bindings}) != len(bindings)):
        raise ValueError("invalid or duplicate source binding symbols")
    return [p for p in patterns if any(
        all(key in b and b[key] == value for key, value in p.items()) for b in bindings)]


def bind_source_captures(snapshot: object, manifest: object) -> dict[str, dict[str, object]]:
    """Join one native occurrence to emitted capture terms, not a lowering certificate."""
    source_binding_matches(snapshot, [])
    if snapshot.get("complete") is not True:
        raise ValueError("source binding snapshot is incomplete")
    if (not isinstance(manifest, dict) or manifest.get("scope") != "rule_source_captures"
            or not isinstance(manifest.get("captures"), list) or not manifest["captures"]):
        raise ValueError("missing source capture manifest")

    def paths(entry: dict[str, object]) -> list[str]:
        locations = entry.get("source_paths")
        if (not isinstance(locations, list) or not locations
                or any(not isinstance(p, str) or not re.fullmatch(
                    r"r(?:/\d+)*/[tapsfneowmbrhvc]:\d+(?:/[A-Za-z][A-Za-z0-9_]*:\d+)*", p)
                       for p in locations) or len(set(locations)) != len(locations)):
            raise ValueError("invalid or duplicate source capture paths")
        return locations

    by_path = {}
    for binding in snapshot["symbols"]:
        if (binding.get("bound") is not True or binding.get("unsupported_payload")
                or not isinstance(binding.get("kind"), str)
                or not re.fullmatch(r"[tapsfneowmbrhvc]", binding["kind"])
                or not any(key in binding for key in ("expression", "expressions", "columns", "orders", "frames"))
                or "expression" in binding and not isinstance(binding["expression"], dict)
                or "columns" in binding and not isinstance(binding["columns"], list)
                or "expressions" in binding and (not isinstance(binding["expressions"], list)
                    or any(not isinstance(e, dict) for e in binding["expressions"]))
                or "orders" in binding and (binding["kind"] != "o"
                    or not isinstance(binding["orders"], list)
                    or any(not isinstance(order, list)
                           or any(not isinstance(key, dict) for key in order)
                           for order in binding["orders"]))
                or "frames" in binding and (binding["kind"] != "m"
                    or not isinstance(binding["frames"], list)
                    or any(not isinstance(frame, dict) for frame in binding["frames"]))):
            raise ValueError("source capture has no complete native binding")
        for path in paths(binding):
            if path in by_path:
                raise ValueError("source capture path has multiple owners")
            by_path[path] = binding
    result = {}
    owners = set()
    for capture in manifest["captures"]:
        if (not isinstance(capture, dict) or not isinstance(capture.get("term"), str)
                or not capture["term"] or capture["term"] in result):
            raise ValueError("invalid or duplicate kernel capture term")
        locations = paths(capture)
        binding = by_path.get(locations[0])
        if (binding is None or binding.get("kind") != capture.get("kind")
                or any(by_path.get(path) is not binding for path in locations)
                or set(binding["source_paths"]) != set(locations)):
            raise ValueError("kernel capture does not identify the same native source")
        if id(binding) in owners:
            raise ValueError("native source has multiple kernel capture owners")
        owners.add(id(binding))
        result[capture["term"]] = binding
    return result


def root_column_changes(source, target):
    def facts(snapshot):
        roots = [n.get("column_facts") for n in snapshot["nodes"] if n.get("path") == "r"]
        if len(roots) != 1 or not isinstance(roots[0], dict):
            raise ValueError("root column comparison requires one captured root with column facts")
        return roots[0]

    before, after = facts(source), facts(target)
    return [
        {"field": key, **({"source": before[key]} if key in before else {}),
         **({"target": after[key]} if key in after else {})}
        for key in sorted(before.keys() | after.keys())
        if key not in before or key not in after or before[key] != after[key]]


def source_route_occurrences(records: list[dict[str, object]], patterns=()) -> list[dict[str, object]]:
    """Pair ordered production observations, not source lowering or rewrite certificates.

    A pre-view route tree and a post-evaluation model are distinct objects. Their
    coherent trace identity permits checking them together, not assuming equality.
    """
    compare_roots = {p["rule_hash"] for p in patterns if "root_column_changes" in p}
    interfaces = []
    for pattern in patterns:
        if "memo_output_columns" in pattern:
            if type(pattern.get("candidate_sequence")) is not int and not (
                    pattern.get("source_tree") and pattern.get("target_operators")):
                raise ValueError("Memo output check requires a candidate sequence or source and target trees")
            interfaces.append(pattern)
    active = None
    occurrences = []
    for record in records:
        kind = record.get("kind")
        if kind == "rule_route":
            active = record
        elif kind == "experiment_outcome" or (kind == "rule_route_outcome" and active
                and record.get("route_sequence") == active.get("route_sequence")):
            active = None
        elif kind == "rule_candidate" and active:
            context = active.get("route_input_context")
            binding = record.get("binding_context")
            if (not isinstance(context, dict) or "plan_template" not in context
                    or not isinstance(binding, dict) or "source_bindings" not in binding
                    or record.get("status") not in ("ready_cbo", "ready_rbo")):
                continue
            if active.get("context_resolution_errors") or record.get("context_resolution_errors"):
                raise ValueError("unresolved source route context")
            if (context.get("capture") != "before_evaluation"
                    or context.get("scope") != "source_before_match_view"
                    or binding.get("capture") != "after_evaluation"):
                raise ValueError("source route has the wrong capture phase")
            if (type(active.get("route_sequence")) is not int or active["route_sequence"] < 1
                    or type(record.get("sequence")) is not int or record["sequence"] < 1
                    or context.get("template_route") != active["route_sequence"]
                    or type(context.get("template_route")) is not int
                    or record.get("evaluated") is not True):
                raise ValueError("source route has no evaluated occurrence identity")
            if (not isinstance(active.get("experiment"), str) or not active["experiment"]
                    or active["experiment"] != record.get("experiment")
                    or any(type(active.get(key)) is not int or active[key] < 0
                           or type(record.get(key)) is not int or active[key] != record[key]
                           for key in ("group", "group_expression", "memo_version"))):
                raise ValueError("source route and candidate belong to different Memo states")
            fingerprint = context.get("template_fingerprint")
            input_context = record.get("input_context")
            if (not isinstance(fingerprint, str) or not re.fullmatch(r"[0-9a-f]{16}", fingerprint)
                    or fingerprint != record.get("source_fingerprint")
                    or not isinstance(input_context, dict)
                    or not isinstance(input_context.get("root"), dict)
                    or fingerprint != input_context["root"].get("reference_key")):
                raise ValueError("source route does not identify the candidate input")
            if (not isinstance(record.get("rule_hash"), str) or not record["rule_hash"]
                    or record["rule_hash"] != binding.get("rule_hash")):
                raise ValueError("source route bindings belong to another rule")
            source_binding_matches(binding["source_bindings"], [])
            snapshot = context["plan_template"]
            if (binding["source_bindings"].get("complete") is not True
                    or not isinstance(snapshot, dict) or snapshot.get("complete") is not True
                    or snapshot.get("schema") != "pgorca.dsl.plan-template.v1"
                    or not isinstance(snapshot.get("nodes"), list) or not snapshot["nodes"]
                    or any(not isinstance(n, dict) or not isinstance(n.get("orca_operator"), str)
                           for n in snapshot["nodes"])):
                raise ValueError("source route has an incomplete tree or binding model")
            occurrence = {"rule_hash": record["rule_hash"], "source_fingerprint": fingerprint,
                "route_sequence": active["route_sequence"], "candidate_sequence": record["sequence"],
                "operators": [n["orca_operator"] for n in snapshot["nodes"]],
                "snapshot": snapshot, "bindings": binding["source_bindings"]}
            tree = context.get("source_tree")
            if (isinstance(tree, dict) and tree.get("encoding") == "preorder_operator_arity"
                    and tree.get("complete") is True and isinstance(tree.get("nodes"), str)):
                occurrence["source_tree"] = tree["nodes"]
            if "target_context" in binding:
                target = binding["target_context"]
                if (not isinstance(target, dict) or target.get("capture") != "after_instantiation"
                        or target.get("scope") != "constructed_rule_target"
                        or not isinstance(target.get("fingerprint"), str)
                        or not re.fullmatch(r"[0-9a-f]{16}", target["fingerprint"])
                        or target["fingerprint"] != record.get("target_fingerprint")):
                    raise ValueError("source route does not identify the constructed target")
                actual_target = target.get("plan_template")
                if (not isinstance(actual_target, dict) or actual_target.get("complete") is not True
                        or actual_target.get("schema") != "pgorca.dsl.plan-template.v1"
                        or not isinstance(actual_target.get("nodes"), list) or not actual_target["nodes"]
                        or any(not isinstance(n, dict) or not isinstance(n.get("orca_operator"), str)
                               for n in actual_target["nodes"])):
                    raise ValueError("source route has an incomplete target tree")
                occurrence.update(target_snapshot=actual_target,
                    target_operators=[n["orca_operator"] for n in actual_target["nodes"]])
                if record["rule_hash"] in compare_roots:
                    occurrence["root_column_changes"] = root_column_changes(snapshot, actual_target)
                if "construction" in target:
                    occurrence["construction"] = target["construction"]
            requests = [p for p in interfaces if all(occurrence.get(k) == v for k, v in p.items()
                        if k not in ("memo_output_columns", "memo_output_ports"))]
            if requests and all("candidate_sequence" not in p for p in requests):
                outcomes = [r.get("status") for r in records if r.get("kind") == "rule_candidate_outcome"
                            and r.get("experiment") == record["experiment"] and r.get("rule_hash") == record["rule_hash"]
                            and r.get("candidate_sequence") == record["sequence"]]
                if outcomes == ["memo_duplicate"]:
                    requests = []
                elif outcomes != ["memo_inserted"]:
                    raise ValueError("source route has no unique Memo insertion outcome")
            if requests:
                from memo_scope import memo_output_columns
                columns = memo_output_columns(records, occurrence, record["experiment"])
                occurrence["memo_output_columns"] = columns
                if any("memo_output_ports" in p for p in requests):
                    nodes = {n["path"]: n for n in snapshot["nodes"]}
                    occurrence["memo_output_ports"] = {
                        path: [c["id"] for c in columns if c in nodes[path]["column_facts"]["output"]]
                        for path in nodes["r"]["relational_children"]}
            occurrences.append(occurrence)
    for p in interfaces:
        if "candidate_sequence" not in p and sum(all(o.get(k) == v for k, v in p.items()) for o in occurrences) > 1:
            raise ValueError("source, target and output interface identify multiple Memo candidates")
    return occurrences


def native_rule_texts(output: str) -> dict[str, str]:
    """Use ORCA's canonical printer, never hash/parse raw fixture lines."""
    rules = {}
    for text in re.findall(r"^Rule: ([^\r\n]+)$", output, re.MULTILINE):
        identity = 0xcbf29ce484222325
        for byte in text.encode("ascii"):
            identity = ((identity ^ byte) * 0x100000001b3) & ((1 << 64) - 1)
        key = f"{identity:016x}"
        if key in rules and rules[key] != text:
            raise ValueError("canonical rule identity collision in trace")
        rules[key] = text
    return rules


def native_server_abi():
    """The E2E server is started from this same local PostgreSQL installation."""
    import hashlib
    config = pathlib.Path(os.environ["PG_CONFIG"]).resolve()
    include = subprocess.check_output([str(config), "--includedir-server"], text=True, timeout=10).strip()
    header = pathlib.Path(include) / "pg_config.h"
    macros = subprocess.check_output(["cc", "-dM", "-E", "-include", str(header), "-"],
                                     input="", text=True, timeout=10)
    word_size = re.search(r"^#define SIZEOF_VOID_P ([48])$", macros, re.MULTILINE)
    if not word_size:
        raise ValueError("unknown local PostgreSQL server ABI")
    return {"pg_config": str(config), "configuration_header": str(header),
            "header_digest": hashlib.sha256(header.read_bytes()).hexdigest(),
            "byteorder": "big" if re.search(r"^#define WORDS_BIGENDIAN\b", macros, re.MULTILINE) else "little",
            "word_size": int(word_size[1])}


def check_native_routes(expected: dict[str, object], output: str, destination: pathlib.Path) -> int:
    """Check all occurrences selected by the expectation, including their actual target."""
    receipt_fields = expected.get("native_receipt_fields", {})
    if not isinstance(receipt_fields, dict):
        raise ValueError("native_receipt_fields must be an object")
    if "native_environment_domain" in expected:
        receipt_fields = {**receipt_fields, "environment_domain": expected["native_environment_domain"]}
    patterns = expected.get("rule_source_routes", [])
    if not patterns:
        if receipt_fields or "native_template_proof_route" in expected:
            raise ValueError("native receipt checks require a captured source route")
        return 0
    observation = expected.get("native_observation", "exact_tree")
    if observation not in ("exact_tree", "ordered_outcomes", "all_source_outputs", "source_outputs", "dsl_source_outputs", "sql_value_outputs", "source_row_stream", "selected_scalar_consumer", "deferred_query", "deferred_rule", "restored_function_program", "closed_group_bag_outcomes", "correlated_group_bag_outcomes", "closed_apply_bag_outcomes", "shared_input_prefixes", "memo_outputs", "project_set_stream", "project_set_template"):
        raise ValueError("unknown native instance observation")
    proof_options = {}
    if "native_template_proof_route" in expected:
        route = expected["native_template_proof_route"]
        if route not in ("automatic", "manual") or observation not in (
                "exact_tree", "ordered_outcomes", "all_source_outputs", "source_outputs",
                "dsl_source_outputs", "sql_value_outputs", "deferred_rule", "project_set_template"):
            raise ValueError("unsupported template proof route or observation")
        proof_options["template_proof_route"] = route
    equivalence = expected.get("native_equivalence_mode", "OUTCOME_EQ")
    if equivalence not in ("OUTCOME_EQ", "BAG_EQ", "BAG_OUTCOME_EQ") or (
            observation in ("all_source_outputs", "ordered_outcomes", "source_row_stream", "selected_scalar_consumer", "deferred_query", "deferred_rule", "restored_function_program", "project_set_stream", "project_set_template") and equivalence != "OUTCOME_EQ") or (
            observation in ("source_outputs", "dsl_source_outputs", "sql_value_outputs", "closed_group_bag_outcomes", "correlated_group_bag_outcomes", "closed_apply_bag_outcomes", "shared_input_prefixes", "memo_outputs") and equivalence != "BAG_OUTCOME_EQ"):
        raise ValueError("unsupported native instance equivalence mode")
    # Reuse the regular expectation validator and the maintained trace reader.
    if actual_plan({"rule_source_routes": patterns}, output)["rule_source_routes"] != patterns:
        raise ValueError("native instance check requires every expected source route")
    import ml_orca_test_support
    from ml_orca.collect.run_workload_comparison import trace_records
    sys.path.insert(0, str(pathlib.Path(os.environ["WETUNE_HOME"]) / "formalsql"))
    from native_instance import check_native_instance
    rules = native_rule_texts(output)
    checked = 0
    records = trace_records(output)
    def query_input():
        callers = [r["value"].get("input_context", {}).get("plan_template") for r in records
                   if r.get("kind") == "candidate_context" and r.get("field") == "query_input_context"]
        if len(callers) != 1 or not isinstance(callers[0], dict):
            raise ValueError("expected one actual query-input capture")
        return callers[0]

    for occurrence in source_route_occurrences(records, patterns):
        if not any(all(occurrence.get(key) == value for key, value in pattern.items())
                   for pattern in patterns):
            continue
        if "target_snapshot" not in occurrence:
            raise ValueError("native instance check requires the same occurrence's constructed target")
        rule = rules.get(occurrence["rule_hash"])
        if rule is None:
            raise ValueError("native instance check requires the hash-matched canonical rule text")
        path = destination / f"route-{occurrence['route_sequence']}-candidate-{occurrence['candidate_sequence']}"
        path.mkdir(parents=True, exist_ok=True)
        (path / "receipt.json").unlink(missing_ok=True)
        (path / "occurrence.json").write_text(canonical(occurrence), encoding="utf-8")
        if observation == "shared_input_prefixes":
            from native_shared_inputs import check_shared_inputs
            evidence = expected.get("execution_observation", {})
            if not isinstance(evidence, dict) or evidence.keys() - {"first_row_readers", "append_output_source", "reader_startup", "hash_join_members"}:
                raise ValueError("unsupported shared input execution observation")
            check_shared_inputs(rule, occurrence, output, native_server_abi()["byteorder"], path,
                                first_row_readers=evidence.get("first_row_readers", ()),
                                append_output_source=evidence.get("append_output_source"),
                                reader_startup=evidence.get("reader_startup", False),
                                hash_join_members=evidence.get("hash_join_members", False))
        elif observation == "project_set_template":
            from native_project_set_template import check_project_set_template
            (path / "rule.txt").write_text(rule + "\n", encoding="utf-8")
            check_project_set_template(rule, occurrence["snapshot"], occurrence["target_snapshot"],
                                       lambda manifest: bind_source_captures(occurrence["bindings"], manifest), path,
                                       **proof_options)
        elif observation == "project_set_stream":
            from native_project_set import check_project_set_observation
            (path / "rule.txt").write_text(rule + "\n", encoding="utf-8")
            check_project_set_observation(occurrence["snapshot"], occurrence["target_snapshot"], path)
        elif observation == "closed_apply_bag_outcomes":
            from native_apply_observation import check_apply_observation
            (path / "rule.txt").write_text(rule + "\n", encoding="utf-8")
            check_apply_observation(occurrence["snapshot"], occurrence["target_snapshot"], path)
        elif observation in ("closed_group_bag_outcomes", "correlated_group_bag_outcomes"):
            from native_group_observation import check_group_observation
            from native_values import snapshot_node
            correlated = bool(snapshot_node(occurrence["snapshot"])["column_facts"].get("outer"))
            if correlated != (observation == "correlated_group_bag_outcomes"):
                raise ValueError("captured Group has a different outer frame scope")
            check_group_observation(occurrence["snapshot"], occurrence["target_snapshot"], path)
        elif observation == "restored_function_program":
            from native_function_instance import check_function_instance
            check_function_instance(rule, occurrence["snapshot"], occurrence["target_snapshot"],
                                    lambda manifest: bind_source_captures(occurrence["bindings"], manifest), path)
        elif observation == "memo_outputs":
            from native_memo_observation import check_memo_observation
            (path / "rule.txt").write_text(rule + "\n", encoding="utf-8")
            check_memo_observation(occurrence["snapshot"], occurrence["target_snapshot"],
                                   occurrence.get("memo_output_columns"), path)
        elif observation == "deferred_query":
            from native_subplan_consumer import check_subplan_query_observation
            (path / "rule.txt").write_text(rule + "\n", encoding="utf-8")
            check_subplan_query_observation(occurrence["snapshot"], occurrence["target_snapshot"], path)
        elif observation == "selected_scalar_consumer":
            from native_execution_observation import check_execution_observation
            evidence = expected.get("execution_observation")
            if not isinstance(evidence, dict) or "byteorder" in evidence:
                raise ValueError("execution observation requires paths and the actual server ABI")
            evidence = dict(evidence)
            if "parameter_context" in evidence:
                raise ValueError("inherited parameters require one actual query-input capture")
            if "parameter_input_path" in evidence:
                evidence["parameter_context"] = {
                    "snapshot": query_input(), "input_path": evidence.pop("parameter_input_path")}
            abi = native_server_abi()
            (path / "server-abi.json").write_text(canonical(abi), encoding="utf-8")
            (path / "rule.txt").write_text(rule + "\n", encoding="utf-8")
            # This proves the selected occurrence only, not a rule artifact.
            check_execution_observation(occurrence["snapshot"], occurrence["target_snapshot"], output,
                                        {**evidence, "byteorder": abi["byteorder"]}, path)
        else:
            scoped = {}
            row_interfaces = {"dsl_source_outputs": "dsl_outputs", "sql_value_outputs": "sql_value_outputs"}
            if observation in row_interfaces:
                scoped["row_interface"] = row_interfaces[observation]
            root_frame = occurrence["rule_hash"] in expected.get("memo_root_frame", [])
            if root_frame or occurrence["rule_hash"] in expected.get("memo_frame_columns", {}):
                from memo_scope import memo_frame_columns
                scoped["frame_columns"] = memo_frame_columns(
                    records, occurrence["rule_hash"], occurrence["candidate_sequence"], require_root_frame=root_frame)
                if root_frame:
                    scoped["root_frame"] = True
            if "native_enclosing_source_path" in expected:
                scoped["enclosing_source"] = (query_input(), expected["native_enclosing_source_path"])
            check_native_instance(rule, occurrence["snapshot"], occurrence["target_snapshot"],
                                  lambda manifest: bind_source_captures(occurrence["bindings"], manifest), path,
                                  observe_compute=observation == "all_source_outputs", **scoped, **proof_options,
                                  **({"ordered": True} if observation == "ordered_outcomes" else {}),
                                  **({"observe_deferred": True} if observation == "deferred_rule" else {}),
                                  equivalence_mode=equivalence,
                                  **({"observe_outputs": True} if observation in ("source_outputs", "dsl_source_outputs", "sql_value_outputs") else {}),
                                  **({"execution_model": "ROW_STREAM"} if observation == "source_row_stream" else {}))
        if receipt_fields:
            receipt = json.loads((path / "receipt.json").read_text(encoding="utf-8"))
            for field, value in {**receipt_fields, "kernel_checked": True}.items():
                if field not in receipt or type(receipt[field]) is not type(value) or receipt[field] != value:
                    raise ValueError(f"kernel receipt does not establish {field}={value!r} for {path.name}")
        checked += 1
    if not checked:
        raise ValueError("native instance check captured no matching occurrences")
    return checked


def actual_plan(expected: dict[str, object], output: str) -> dict[str, object]:
    captures = None
    actual = {
        key: expected[key]
        for key in (
            "name", "dsl", "xform_trace", "memo_trace", "dphyper", "dphyper_edge_budget",
            "dphyper_pair_budget", "dphyper_shadow", "native", "trace", "verbose", "analyze", "debug_plan",
            "disable_xforms", "policy", "stats_experiment", "assert_maxonerow", "cte_inlining", "cte_inlining_bound", "outer_join_reduction", "native_observation",
            "native_equivalence_mode", "native_environment_domain", "native_template_proof_route", "execution_observation", "native_enclosing_source_path", "native_receipt_fields"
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
        import ml_orca_test_support  # Reuse versioned edge/batch decoding.
        from ml_orca.collect.run_workload_comparison import trace_records
        patterns = expected["rule_edges"]
        if not isinstance(patterns, list) or any(
            not isinstance(edge, dict) or not {"src_rule", "dst_rule"} <= edge.keys()
            for edge in patterns
        ):
            raise ValueError("rule_edges requires source/destination rule patterns")
        records = trace_records(output)
        edges = [row for row in records if row.get("kind") == "rule_edge"]
        if any("to_captured_candidate" in p for p in patterns):
            routes = expected.get("rule_source_routes", [])
            captures = source_route_occurrences(records, routes)
            destinations = {(o["rule_hash"], o["candidate_sequence"]) for o in captures
                            if any(all(o.get(k) == v for k, v in p.items()) for p in routes)}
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
        import ml_orca_test_support  # Locate the maintained trace reader.
        from ml_orca.collect.run_workload_comparison import trace_records
        contexts = [row["value"]["input_context"] for row in trace_records(output)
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
        import ml_orca_test_support
        from ml_orca.collect.run_workload_comparison import trace_records
        patterns = expected["rule_source_routes"]
        if (not isinstance(patterns, list) or any(not isinstance(p, dict)
                or not isinstance(p.get("rule_hash"), str) or not p["rule_hash"]
                or not isinstance(p.get("operators"), list) or not p["operators"]
                or any(not isinstance(op, str) for op in p["operators"])
                or "route_sequence" in p and (type(p["route_sequence"]) is not int
                    or p["route_sequence"] < 1) for p in patterns)):
            raise ValueError("source route checks require a rule identity and ordered operators")
        if captures is None:
            captures = source_route_occurrences(trace_records(output), patterns)
        actual["rule_source_routes"] = [p for p in patterns if any(
            all(key in capture and capture[key] == value for key, value in p.items())
            for capture in captures)]
    if "rule_binding_matches" in expected:
        import ml_orca_test_support
        from ml_orca.collect.run_workload_comparison import trace_records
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
        for event in trace_records(output):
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
        import ml_orca_test_support
        from ml_orca.collect.run_workload_comparison import trace_records
        from memo_scope import memo_frame_columns
        records = trace_records(output)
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


def minimal_rule_sets(args, query, expectation, postgres_rows, artifact):
    """Inclusion-minimal default-CBO subsets that produce each operator anywhere in the memo."""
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
    plan = {**replacement, "trace": True, "xform_trace": True, "policy": "subset.policy"}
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
                present = sorted(minima.keys() & observed)
                observations.append({"enabled": list(subset), "present": present})
                for op in present:
                    if not any(set(prior).issubset(subset) for prior in minima[op]):
                        minima[op].append(list(subset))
    artifact.write_text(canonical({"candidates": rules, "observations": observations}), encoding="utf-8")
    return {"candidates": rules, "minimal_for_operator": minima}


def canonical(value: dict[str, object]) -> str:
    return json.dumps(value, indent=2, ensure_ascii=False) + "\n"


def selected(case_name: str, patterns: list[str]) -> bool:
    return any(fnmatch.fnmatchcase(case_name, pattern) for pattern in patterns)


def main() -> int:
    args = parse_args()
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
        expect_path = args.expect_dir / f"{case_name}.expect"
        expected_text = expect_path.read_text(encoding="utf-8")
        expectation = json.loads(expected_text)
        validate_replacement_matrix(expectation)
        query = sql_path.read_text(encoding="utf-8").strip()
        actual = {
            key: expectation[key]
            for key in ("description", "replacement")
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
                actual["plans"].append(actual_plan(plan, output))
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
