"""Import V2 replacements into the current database via validated INSERT RULE."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess

from replacement_contract import validate_replacement_matrix

ROOT = Path(__file__).resolve().parent


def candidate_groups():
    # A joint witness relates two sets. Membership alone never proves substitution.
    groups = defaultdict(set)
    for path in sorted((ROOT / "e2e/expect").glob("*.expect")):
        case = json.loads(path.read_text())
        if "replacement" not in case:
            continue
        validate_replacement_matrix(case)
        for identity in case["replacement"]["dsl_rule_hashes"]:
            if not re.fullmatch("[0-9a-f]{16}", identity):
                raise ValueError(f"invalid rule hash in {path}")
            groups[identity].update(case["replacement"]["xforms"])
    return groups


def rows(path):
    lines = path.read_text().splitlines()
    if not lines or lines[0] != "# syntax: v2":
        raise ValueError(f"expected a V2 rule library: {path}")
    for index, line in enumerate(lines):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if lines[index - 1].startswith("# file-only:"):
            continue
        yield path.stem + "_" + str(index + 1), line.strip()


def literal(value):
    return "'" + value.replace("'", "''") + "'"


def load_sql(framework=False):
    paths = [ROOT / "rules/orca_replacements.rules"]
    if framework:
        paths.insert(0, ROOT / "rules/framework.rules")
    entries = [entry for path in paths for entry in rows(path)]
    values = ",\n".join(f"({i},{literal(name)},{literal(rule)})"
                        for i, (name, rule) in enumerate(entries))
    groups = ",\n".join(f"('{key}', ARRAY[{','.join(map(literal, sorted(names)))}])"
                        for key, names in candidate_groups().items())
    return f"""SET LOCAL standard_conforming_strings = on;
SET LOCAL pg_orca.enable_orca = off;
LOCK TABLE pg_catalog.pg_orca_rule IN SHARE ROW EXCLUSIVE MODE;
CREATE TEMP TABLE seed_rules (pos int, label text, body text) ON COMMIT DROP;
INSERT INTO seed_rules VALUES {values};
SELECT format('INSERT RULE %L AS %L', label, body) FROM seed_rules
WHERE NOT EXISTS (SELECT FROM pg_catalog.pg_orca_rule WHERE rule_text = body)
ORDER BY pos
\\gexec
CREATE TEMP TABLE seed_groups (identity text PRIMARY KEY, names text[]) ON COMMIT DROP;
INSERT INTO seed_groups VALUES {groups};
DO $$ BEGIN
    IF EXISTS (SELECT identity FROM seed_groups EXCEPT
               SELECT rule_hash FROM pg_catalog.pg_orca_rule JOIN seed_rules ON body = rule_text)
    THEN RAISE EXCEPTION 'replacement matrix references a rule outside the imported library';
    END IF;
END $$;
UPDATE pg_catalog.pg_orca_rule r SET replaces_xforms = g.names
FROM seed_groups g
WHERE r.rule_hash = g.identity AND r.replaces_xforms IS NULL
AND EXISTS (SELECT FROM seed_rules WHERE body = r.rule_text);
SELECT count(*) AS rules, count(replaces_xforms) AS tagged FROM pg_catalog.pg_orca_rule;
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--framework", action="store_true", help="include non-identity E2E probes")
    parser.add_argument("--psql", default="psql")
    args = parser.parse_args()
    subprocess.run([args.psql, "-Xq", "-v", "ON_ERROR_STOP=1", "-1", "-f", "-"],
                   input=load_sql(args.framework), text=True, check=True)
