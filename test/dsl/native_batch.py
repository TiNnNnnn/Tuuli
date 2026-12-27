"""Check a saved batch of native plans independently of PostgreSQL."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from fnmatch import fnmatchcase
import hashlib
import json
from pathlib import Path
import sys
from time import monotonic
import traceback


def capture(plan, output):
    return {"plan": plan, "sha256": hashlib.sha256(output.encode()).hexdigest()}


def requested(plan):
    return any(key in plan for key in ("rule_source_routes", "native_receipt_fields",
                                       "native_environment_domain", "native_template_proof_route", "native_grouped_presence"))


def _check(task):
    checker, source, root, name, entry = task
    start = monotonic()
    try:
        (root / f"{name}.native-error.log").unlink(missing_ok=True)
        output = (source / f"{name}.plan").read_bytes()
        if hashlib.sha256(output).hexdigest() != entry["sha256"]:
            raise ValueError("plan changed since SQL capture")
        count = checker(entry["plan"], output.decode(), root / f"{name}.native-instances")
        if not count:
            raise ValueError("no expected source routes")
        result = {"checked": count}
    except Exception as error:
        # Keep the other cases running, including when one proof times out.
        (root / f"{name}.native-error.log").write_text(traceback.format_exc(), encoding="utf-8")
        result = {"checked": 0, "error": f"{type(error).__name__}: {error}"[:400]}
    return {**result, "seconds": round(monotonic() - start, 3)}


def verify(source, captures, checker, jobs=1, *, pattern=None, failed=False):
    if any(not name or Path(name).name != name for name in captures):
        raise ValueError("invalid capture name")
    root = source
    if pattern is not None or failed:
        # A partial run cannot replace the last full report or its receipts.
        root = source / "replay"
        if failed:
            previous = json.loads((source / "native-results.json").read_text(encoding="utf-8"))
            if previous.keys() != captures.keys():
                raise ValueError("full report does not match captured plans")
            captures = {k: v for k, v in captures.items() if not previous[k]["checked"]}
        if pattern is not None:
            captures = {k: v for k, v in captures.items()
                        if fnmatchcase(k, pattern) or fnmatchcase(k.rpartition(".")[0], pattern)}
        root.mkdir(exist_ok=True)
        print(f"Partial replay of {len(captures)} plan(s) in {root}")
    if jobs < 1 or not captures:
        raise ValueError("positive jobs and at least one captured plan required")
    report = root / "native-results.json"
    report.unlink(missing_ok=True)
    tasks = [(checker, source, root, name, entry) for name, entry in captures.items()]
    if jobs == 1:
        results = list(map(_check, tasks))
    else:
        # RuleSolver imports and process state must be isolated across workers.
        with ProcessPoolExecutor(min(jobs, len(tasks))) as pool:
            results = list(pool.map(_check, tasks))
    report.write_text(json.dumps(dict(zip(captures, results)), indent=2) + "\n", encoding="utf-8")
    for name, result in zip(captures, results):
        if "error" in result:
            print(f"native failed {name}: {result['error']}", file=sys.stderr)
    print(f"Conditional native kernel checks: {sum(r['checked'] for r in results)}; not deployment certificates")
    return all(r["checked"] for r in results)


if __name__ == "__main__":
    from native_checks import check_native_routes

    parser = argparse.ArgumentParser(description="Replay saved proof inputs only. Does not run SQL or verify the current build.")
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("-j", "--jobs", type=int, default=1)
    parser.add_argument("-t", "--test", help="case name or case.plan glob, writes to replay/")
    parser.add_argument("--failed", action="store_true", help="retry failures from the last full report")
    args = parser.parse_args()
    batch = json.loads((args.artifacts / "native-captures.json").read_text(encoding="utf-8"))
    sys.exit(0 if verify(args.artifacts, batch, check_native_routes, args.jobs,
                         pattern=args.test, failed=args.failed) else 1)
