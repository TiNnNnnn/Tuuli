"""Verify captured source and target pairs with the selected RuleSolver observation."""

from __future__ import annotations

import json
import os
import pathlib
import re
import subprocess
import sys

from native_routes import bind_source_captures, canonical, match_routes, read_records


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


def _require_receipt(path, fields):
    receipt = json.loads((path / "receipt.json").read_text(encoding="utf-8"))
    for field, value in {**fields, "kernel_checked": True}.items():
        if field not in receipt or type(receipt[field]) is not type(value) or receipt[field] != value:
            raise ValueError(f"kernel receipt does not establish {field}={value!r} for {path.name}")


def check_native_routes(expected: dict[str, object], output: str, destination: pathlib.Path) -> int:
    """Check all occurrences selected by the expectation, including their actual target."""
    receipt_fields = expected.get("native_receipt_fields", {})
    if not isinstance(receipt_fields, dict):
        raise ValueError("native_receipt_fields must be an object")
    if "native_environment_domain" in expected:
        receipt_fields = {**receipt_fields, "environment_domain": expected["native_environment_domain"]}
    patterns = expected.get("rule_source_routes", [])
    if not patterns:
        if receipt_fields or "native_template_proof_route" in expected or "native_grouped_presence" in expected:
            raise ValueError("native receipt checks require a captured source route")
        return 0
    observation = expected.get("native_observation", "exact_tree")
    if observation not in ("exact_tree", "ordered_outcomes", "all_source_outputs", "source_outputs", "dsl_source_outputs", "sql_value_outputs", "source_row_stream", "selected_scalar_consumer", "deferred_query", "deferred_rule", "restored_function_program", "closed_group_bag_outcomes", "correlated_group_bag_outcomes", "closed_apply_bag_outcomes", "shared_input_prefixes", "memo_outputs", "project_set_stream", "project_set_template"):
        raise ValueError("unknown native instance observation")
    if "native_grouped_presence" in expected and (
            expected["native_grouped_presence"] is not True or observation not in ("deferred_rule", "restored_function_program")):
        raise ValueError("grouped presence requires a checked deferred consumer")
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
    records = read_records(output)
    matched, occurrences = match_routes(records, patterns, grouped_presence=expected.get("native_grouped_presence", False))
    if matched != patterns:
        raise ValueError("native instance check requires every expected source route")
    sys.path.insert(0, str(pathlib.Path(os.environ["WETUNE_HOME"]) / "formalsql"))
    from native_instance import check_native_instance
    rules = native_rule_texts(output)
    checked = 0

    def query_input():
        callers = [r["value"].get("input_context", {}).get("plan_template") for r in records
                   if r.get("kind") == "candidate_context" and r.get("field") == "query_input_context"]
        if len(callers) != 1 or not isinstance(callers[0], dict):
            raise ValueError("expected one actual query-input capture")
        return callers[0]

    for occurrence in occurrences:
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
            _require_receipt(path, receipt_fields)
        if "grouped_candidate" in occurrence:
            from native_presence import check_grouped_presence
            grouped = occurrence["grouped_candidate"]
            folder = path / f"grouped-{grouped['candidate_sequence']}"
            check_grouped_presence(occurrence["target_snapshot"], grouped["target_snapshot"], folder)
            _require_receipt(folder, {"observation": "grouped_presence", "correlated_reads_checked": True})
            checked += 1
        checked += 1
    if not checked:
        raise ValueError("native instance check captured no matching occurrences")
    return checked
