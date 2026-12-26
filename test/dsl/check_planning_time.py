"""Opt-in per-SQL planning gate for the isolated cluster started by e2e.sh."""

import json
import os
import subprocess
from collections import defaultdict
from pathlib import Path
from statistics import median

from run_e2e_cases import XFORM_RE, parse_args, policy_setting, read_records, run_plan, run_sql, selected


def inventory(args, policy=None):
    # Each probe opens a fresh backend. Only e2e.sh's disposable bundle changes.
    output = run_plan(args, "SELECT k FROM dsl_eq_right",
                      {"trace": True, "xform_trace": False, "policy": policy})
    if "Optimizer: pg_orca" not in output:
        raise ValueError("rule inventory requires an ORCA plan")
    return {r["rule_hash"]: r["rule_id"] for r in read_records(output)
            if r["kind"] == "rule_summary" and r["policy_enabled"] and r["placement"] == "cbo"}


def configure(args, cases, policy=None):
    # Freeze the roster before applying -t. A one-to-one fixture association
    # controls rule count, not semantic equivalence or complete branch coverage.
    by_xform = defaultdict(set)
    for case in cases.values():
        if len(case["xforms"]) == 1:
            by_xform[case["xforms"][0]].update(case["dsl_rule_hashes"])
    roster = {x: next(iter(h)) for x, h in by_xform.items() if len(h) == 1}
    hashes = set(roster.values())
    if not roster or len(hashes) != len(roster) or not all(map(XFORM_RE.fullmatch, roster)):
        raise ValueError("expected distinct, one-to-one replacement entries")
    rules = inventory(args)
    bundle = Path(os.environ["DSL_E2E_BUNDLE"])
    if bundle != Path(args.host).parent / "e2e.rules" or bundle.is_symlink():
        raise ValueError("expected the temporary E2E rule bundle")
    lines = bundle.read_text().splitlines(keepends=True)
    if missing := hashes.difference(rules):
        raise ValueError(f"replacement identities absent from the trace: {sorted(missing)}")
    ids = {rules[h] for h in hashes}
    bundle.write_bytes(b"")
    if inventory(args):
        raise ValueError("native baseline loaded DSL rules")
    bundle.write_text("".join(line for n, line in enumerate(lines, 1)
                              if n in ids or line.lstrip().startswith("#")))
    if set(inventory(args, policy)) != hashes:
        raise ValueError("enabled CBO rules do not match the replacement roster")
    return roster, bundle


def measure(args, query, roster, bundle, policy=None, *, native_dphyper=False, dsl_dphyper=True):
    # Preprocessing checks loaded source operators even when DSL execution is off.
    # Each block starts a fresh backend and discards its first EXPLAIN.
    xforms = ",".join(sorted(roster))
    settings = policy_setting(args, {"policy": policy})
    setup = ("LOAD 'pg_orca'; SET pg_orca.enable_orca=on;"
             " SET pg_orca.dphyper_shadow=off; SET pg_orca.trace_dsl_rule=off;"
             " SET optimizer_print_xform=off; SET optimizer_print_xform_results=off;")
    explain = f" EXPLAIN (FORMAT JSON, SUMMARY ON) {query.rstrip().removesuffix(';')}\n;"
    samples = {"native": [], "dsl": []}
    library = bundle.read_bytes()
    try:
        for mode, count in (("native", 3), ("dsl", 3), ("dsl", 2), ("native", 2)):
            dsl = mode == "dsl"
            dphyper = dsl_dphyper if dsl else native_dphyper
            bundle.write_bytes(library if dsl else b"")
            sql = (f"{setup} SET pg_orca.enable_dphyper={'on' if dphyper else 'off'};"
                   f" SET pg_orca.enable_dsl_rule={'on' if dsl else 'off'};"
                   f" SET pg_orca.dsl_only_xforms='{xforms if dsl else ''}';"
                   f" {settings if dsl else 'RESET pg_orca.dsl_rule_policy_path;'}")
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
        bundle.write_bytes(library)
    native, dsl = median(samples["native"]), median(samples["dsl"])
    return {"native_ms": native, "dsl_ms": dsl, "samples_ms": samples,
            "status": "pass" if dsl <= native else "slower"}


def main():
    args = parse_args()
    cases = {f.stem: r for f in sorted(args.expect_dir.glob("*.expect"))
             if (r := json.loads(f.read_text()).get("replacement"))}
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
    roster, bundle = configure(args, cases, policy)
    results = {}
    for name in names:
        try:
            results[name] = measure(args, (args.sql_dir / f"{name}.sql").read_text(), roster, bundle,
                                    policy, native_dphyper=dphyper["native"], dsl_dphyper=dphyper["dsl"])
        except (RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
            results[name] = {"status": "error", "reason": str(exc)[:500]}
    report = {"replacements": roster, "policy": policy, "native_library": "empty",
              "dphyper": dphyper, "cases": results}
    path.write_text(json.dumps(report, indent=2) + "\n")
    passed = sum(r["status"] == "pass" for r in results.values())
    print(f"{len(roster)} replacements, {passed}/{len(results)} passed. Report at {path}")
    return int(passed != len(results))


if __name__ == "__main__":
    raise SystemExit(main())
