"""Opt-in per-SQL planning gate for the isolated cluster started by e2e.sh."""

import json
import os
import re
import subprocess
from collections import defaultdict
from pathlib import Path
from statistics import median

from run_e2e_cases import (XFORM_RE, parse_args, policy_setting, read_records, run_plan, run_sql,
                           selected, validate_execution_trace)


def inventory(args, policy=None):
    # Each probe opens a fresh backend. Only the private E2E cluster is modified.
    output = run_plan(args, "SELECT k FROM dsl_eq_right",
                      {"trace": True, "xform_trace": False, "policy": policy})
    if "Optimizer: pg_orca" not in output:
        raise ValueError("rule inventory requires an ORCA plan")
    return {r["rule_hash"]: r["rule_id"] for r in read_records(output)
            if r["kind"] == "rule_summary" and r["policy_enabled"] and r["placement"] == "cbo"}


def roster_for(cases, include_helpers):
    # Freeze the roster before applying -t. A one-to-one fixture association
    # controls rule count, not semantic equivalence or complete branch coverage.
    by_xform = defaultdict(set)
    for expectation in cases.values():
        case = expectation["replacement"]
        if len(case["xforms"]) == 1:
            by_xform[case["xforms"][0]].update(case["dsl_rule_hashes"])
    roster = {x: next(iter(h)) for x, h in by_xform.items() if len(h) == 1}
    hashes = set(roster.values())
    if not roster or len(hashes) != len(roster) or not all(map(XFORM_RE.fullmatch, roster)):
        raise ValueError("expected distinct, one-to-one replacement entries")
    required = {}
    for name, expectation in cases.items():
        case = expectation["replacement"]
        if not set(case["xforms"]) <= roster.keys():
            continue
        targets = set(case["dsl_rule_hashes"])
        if not targets <= hashes:
            continue
        needed = targets.copy()
        if include_helpers:
            # Keep only prerequisites common to every tested route for these targets.
            minima = expectation.get("rule_subset_check", {}).get("minimal_for_operator", {})
            for routes in minima.values():
                paths = [set(route) for route in routes if targets.issubset(route)]
                if paths:
                    needed.update(set.intersection(*paths))
        required[name] = sorted(needed)
    return roster, required


def configure(args, hashes, policy=None):
    rules = inventory(args)
    bundle = Path(os.environ["DSL_E2E_BUNDLE"])
    if bundle != Path(args.host).parent / "e2e.rules" or bundle.is_symlink():
        raise ValueError("expected the temporary E2E rule bundle")
    if missing := hashes.difference(rules):
        raise ValueError(f"replacement identities absent from the trace: {sorted(missing)}")
    if os.getenv("DSL_E2E_CATALOG") == "1":
        data = run_sql(args, "SHOW data_directory", tuples_only=True).strip()
        if Path(data).resolve() != (bundle.parent / "data").resolve():
            raise ValueError("expected the temporary E2E database")
        if not hashes or not all(re.fullmatch("[0-9a-f]{16}", h) for h in hashes):
            raise ValueError("invalid rule roster")
        selected = "rule_hash IN ('" + "','".join(sorted(hashes)) + "')"

        def enable(active):
            value = selected if active else "false"
            run_sql(args, f"UPDATE pg_catalog.pg_orca_rule SET is_enabled = {value} "
                          f"WHERE is_enabled <> ({value})")
    else:
        ids = {rules[h] for h in hashes}
        lines = bundle.read_text().splitlines(keepends=True)
        library = "".join(line for n, line in enumerate(lines, 1)
                          if n in ids or line.lstrip().startswith("#"))

        def enable(active):
            bundle.write_text(library if active else "")

    enable(False)
    if inventory(args):
        raise ValueError("native baseline loaded DSL rules")
    enable(True)
    if set(inventory(args, policy)) != hashes:
        raise ValueError("enabled CBO rules do not match the replacement roster")
    return enable


def measure(args, query, roster, enable, policy=None, *, native_dphyper=False, dsl_dphyper=True,
            required=()):
    # Preprocessing checks loaded source operators even when DSL execution is off.
    # Each block starts a fresh backend and discards its first EXPLAIN.
    xforms = ",".join(sorted(roster))
    settings = policy_setting(args, {"policy": policy})
    setup = ("LOAD 'pg_orca'; SET pg_orca.enable_orca=on;"
             " SET pg_orca.dphyper_shadow=off; SET pg_orca.trace_dsl_rule=off;"
             " SET optimizer_print_xform=off; SET optimizer_print_xform_results=off;")
    query = query.rstrip().removesuffix(";")
    explain = f" EXPLAIN (FORMAT JSON, SUMMARY ON) {query}\n;"
    samples = {"native": [], "dsl": []}
    try:
        for mode, count in (("native", 3), ("dsl", 3), ("dsl", 2), ("native", 2)):
            dsl = mode == "dsl"
            dphyper = dsl_dphyper if dsl else native_dphyper
            enable(dsl)
            sql = (f"{setup} SET pg_orca.enable_dphyper={'on' if dphyper else 'off'};"
                   f" SET pg_orca.enable_dsl_rule={'on' if dsl else 'off'};"
                   f" SET pg_orca.dsl_only_xforms='{xforms if dsl else ''}';"
                   f" {settings if dsl else 'RESET pg_orca.dsl_rule_policy_path;'}")
            if dsl:
                dsl_setup = sql
            output = run_sql(args, sql + explain * (count + 1), tuples_only=True).strip()
            for i in range(count + 1):
                plans, end = json.JSONDecoder().raw_decode(output)
                output = output[end:].lstrip()
                plan, = plans
                if plan.get("Optimizer") != "pg_orca":
                    return {"status": "incomparable", "fallback": mode}
                if i:
                    elapsed = plan.get("Planning Time")
                    if type(elapsed) not in (int, float) or not 0 <= elapsed < float("inf"):
                        raise ValueError(f"invalid {mode} planning time")
                    samples[mode].append(elapsed)
            if output:
                raise ValueError("unexpected output after the last plan")
    finally:
        enable(True)
    native, dsl = median(samples["native"]), median(samples["dsl"])
    result = {"native_ms": native, "dsl_ms": dsl, "samples_ms": samples,
              "status": "pass" if dsl <= native else "slower"}
    if required:
        # Run outside the timed backends, with the same library, policy and join settings.
        output = run_sql(args, dsl_setup + " SET log_min_messages=fatal; SET client_min_messages=log;"
                         " SET pg_orca.trace_dsl_rule=on; SET optimizer_print_xform=on;"
                         f" EXPLAIN (COSTS OFF) {query}\n;")
        validate_execution_trace(output, list(roster))
        applied = {r["rule_hash"] for r in read_records(output)
                   if r["kind"] == "application" and r["status"] == "applied"}
        missing = sorted(set(required) - applied)
        result.update(required=required, applied=sorted(applied), missing=missing)
        if missing:
            result["status"] = "missing"
    return result


def main():
    args = parse_args()
    cases = {f.stem: e for f in sorted(args.expect_dir.glob("*.expect"))
             if (e := json.loads(f.read_text())).get("replacement")}
    patterns = args.cases.split(",") if args.cases else ["*"]
    names = [name for name in cases if selected(name, patterns)]
    if not names:
        raise ValueError("no replacement cases selected")
    path = args.artifact_dir / "planning-time.json"
    path.unlink(missing_ok=True)
    policy = os.environ.get("DSL_E2E_PLANNING_POLICY")
    dphyper = {}
    for mode, default in (("native", "off"), ("dsl", "on")):
        key = f"DSL_E2E_{mode.upper()}_DPHYPER"
        value = os.environ.get(key, default)
        if value not in ("on", "off"):
            raise ValueError(f"{key} must be on or off")
        dphyper[mode] = value == "on"
    include = os.environ.get("DSL_E2E_PLANNING_HELPERS", "off")
    if include not in ("on", "off"):
        raise ValueError("DSL_E2E_PLANNING_HELPERS must be on or off")
    roster, required = roster_for(cases, include == "on")
    hashes = set(roster.values()).union(*required.values())
    enable = configure(args, hashes, policy)
    results = {}
    for name in names:
        try:
            results[name] = measure(args, (args.sql_dir / f"{name}.sql").read_text(), roster, enable,
                                    policy, native_dphyper=dphyper["native"], dsl_dphyper=dphyper["dsl"],
                                    required=required.get(name, ()))
        except (RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
            results[name] = {"status": "error", "reason": str(exc)[:500]}
    report = {"replacements": roster, "policy": policy, "native_library": "empty",
              "dphyper": dphyper, "helpers": sorted(hashes - set(roster.values())), "cases": results}
    path.write_text(json.dumps(report, indent=2) + "\n")
    passed = sum(r["status"] == "pass" for r in results.values())
    scoped = required.keys() & results.keys()
    verified = sum(results[name]["status"] == "pass" for name in scoped)
    print(f"{len(roster)} Xforms, {len(hashes)} DSL rules, {passed}/{len(results)} passed, "
          f"{verified}/{len(scoped)} in scope passed both timing and activation. Report at {path}")
    return int(passed != len(results))


if __name__ == "__main__":
    raise SystemExit(main())
