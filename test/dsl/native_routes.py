"""Resolve source routes and candidate bindings from a single decoded plan."""

from __future__ import annotations

import json
import re


def read_records(output):
    import ml_orca_test_support  # Locate the maintained trace reader.
    from ml_orca.collect.run_workload_comparison import trace_records
    return trace_records(output)


def canonical(value: dict[str, object]) -> str:
    return json.dumps(value, indent=2, ensure_ascii=False) + "\n"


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
            occurrence = {"experiment": active["experiment"], "rule_hash": record["rule_hash"], "source_fingerprint": fingerprint,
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
                occurrence.update(target_snapshot=actual_target, target_fingerprint=target["fingerprint"],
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


def _grouped_candidate(occurrences, selected):
    """A second construction must come from the same evaluated rule binding."""
    if not selected.get("target_operators"):
        raise ValueError("grouped presence requires a constructed target")
    operators = [selected["target_operators"][0], "CLogicalGbAgg", "CLogicalLeftOuterApply"]
    shared = ("experiment", "route_sequence", "rule_hash", "source_fingerprint", "snapshot", "bindings")
    matches = [o for o in occurrences if o["candidate_sequence"] != selected["candidate_sequence"]
               and o.get("target_operators", [])[:len(operators)] == operators
               and all(o[k] == selected[k] for k in shared)]
    if len(matches) != 1:
        raise ValueError("expected one alternative from the same rule binding")
    return {k: matches[0][k] for k in ("candidate_sequence", "target_snapshot")}


def match_routes(records, patterns, *, grouped_presence=False):
    """Return matched expectations in request order and occurrences in trace order."""
    if (not isinstance(patterns, list) or any(not isinstance(p, dict)
            or not isinstance(p.get("rule_hash"), str) or not p["rule_hash"]
            or not isinstance(p.get("operators"), list) or not p["operators"]
            or any(not isinstance(op, str) for op in p["operators"])
            or "route_sequence" in p and (type(p["route_sequence"]) is not int
                or p["route_sequence"] < 1) for p in patterns)):
        raise ValueError("source route checks require a rule identity and ordered operators")
    occurrences = source_route_occurrences(records, patterns)
    matched = set()
    selected = []
    for occurrence in occurrences:
        hits = [i for i, pattern in enumerate(patterns)
                if all(key in occurrence and occurrence[key] == value for key, value in pattern.items())]
        if hits:
            matched.update(hits)
            if grouped_presence:
                occurrence = dict(occurrence, grouped_candidate=_grouped_candidate(occurrences, occurrence))
            selected.append(occurrence)
    return [p for i, p in enumerate(patterns) if i in matched], selected


def capture_config(patterns, *, trace_edges=False):
    """Select a source fingerprint, optionally restricted to one route ordinal."""
    selector = None
    if not isinstance(patterns, list) or not patterns:
        raise ValueError("missing source route patterns")
    for pattern in patterns:
        if not isinstance(pattern, dict):
            raise ValueError("invalid source route pattern")
        route, fingerprint = pattern.get("route_sequence"), pattern.get("source_fingerprint")
        if (("route_sequence" in pattern and (type(route) is not int or route < 1))
                or not isinstance(fingerprint, str)
                or not re.fullmatch(r"[0-9a-f]{16}", fingerprint)):
            raise ValueError("capture requires a source fingerprint and a positive route when specified")
        if selector and selector != (route, fingerprint):
            raise ValueError("conflicting source routes in one capture")
        selector = route, fingerprint
    ordinal = f"template_route: {route}\n" if route is not None else ""
    return ("experiment: native-route\ndiscover: false\n"
            f"trace_rule_edges: {'true' if trace_edges else 'false'}\n"
            f"{ordinal}template_fingerprint: {fingerprint}\n"
            "template_root: r\ntemplate_bindings: true\ncardinalities:\n")


def draft_routes(records):
    """Draft structural assertions only. Review against independent SQL and provenance checks."""
    patterns = []
    for item in source_route_occurrences(records):
        if not item.get("target_operators"):
            raise ValueError("candidate has no constructed target")
        pattern = {key: item[key] for key in (
            "rule_hash", "route_sequence", "source_fingerprint", "target_fingerprint",
            "operators", "target_operators")}
        if pattern not in patterns:
            patterns.append(pattern)
    if not patterns:
        raise ValueError("no evaluated source/target pairs")
    return patterns
