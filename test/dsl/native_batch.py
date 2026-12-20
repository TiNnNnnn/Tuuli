"""Check a saved batch of native plans independently of PostgreSQL."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path
import sys
import traceback


def capture(plan, output):
    return {"plan": plan, "sha256": hashlib.sha256(output.encode()).hexdigest()}


def requested(plan):
    return any(key in plan for key in ("rule_source_routes", "native_receipt_fields",
                                       "native_environment_domain", "native_template_proof_route"))


def _check(task):
    checker, root, name, entry = task
    try:
        if Path(name).name != name:
            raise ValueError("invalid capture name")
        (root / f"{name}.native-error.log").unlink(missing_ok=True)
        output = (root / f"{name}.plan").read_bytes()
        if hashlib.sha256(output).hexdigest() != entry["sha256"]:
            raise ValueError("plan changed since SQL capture")
        count = checker(entry["plan"], output.decode(), root / f"{name}.native-instances")
        if not count:
            raise ValueError("no expected source routes")
        return {"checked": count}
    except Exception as error:
        # Keep the other cases running, including when one proof times out.
        (root / f"{Path(name).name}.native-error.log").write_text(traceback.format_exc(), encoding="utf-8")
        return {"checked": 0, "error": f"{type(error).__name__}: {error}"[:400]}


def verify(root, captures, checker, jobs=1):
    if jobs < 1 or not captures:
        raise ValueError("positive jobs and at least one captured plan required")
    report = root / "native-results.json"
    report.unlink(missing_ok=True)
    tasks = [(checker, root, name, entry) for name, entry in captures.items()]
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
    from run_e2e_cases import check_native_routes

    parser = argparse.ArgumentParser(description="Replay saved proof inputs only. Does not run SQL or verify the current build.")
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("-j", "--jobs", type=int, default=1)
    args = parser.parse_args()
    batch = json.loads((args.artifacts / "native-captures.json").read_text(encoding="utf-8"))
    sys.exit(0 if verify(args.artifacts, batch, check_native_routes, args.jobs) else 1)
