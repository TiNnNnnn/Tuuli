#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
RULE_FILE="${DSL_RULE_FILE:-$SCRIPT_DIR/rules/framework.rules}"
REPLACEMENT_RULE_FILE="${DSL_REPLACEMENT_RULE_FILE:-$SCRIPT_DIR/rules/orca_replacements.rules}"
SQL_DIR="${DSL_E2E_SQL_DIR:-$SCRIPT_DIR/e2e/sql}"
EXPECT_DIR="${DSL_E2E_EXPECT_DIR:-$SCRIPT_DIR/e2e/expect}"
POLICY_DIR="${DSL_E2E_POLICY_DIR:-$SCRIPT_DIR/rules}"
RESULT_DIR="${DSL_E2E_RESULT_DIR:-$SCRIPT_DIR/e2e/output}"
DIFF_DIR="${DSL_E2E_DIFF_DIR:-$SCRIPT_DIR/e2e/diff}"
ARTIFACT_DIR="${DSL_E2E_OUTPUT_DIR:-$REPO_ROOT/output/dsl-e2e}"
PG_CONFIG="${PG_CONFIG:-$(command -v pg_config || true)}"
PORT="${DSL_E2E_PORT:-55439}"

fail()
{
    echo "DSL E2E FAILED: $*" >&2
    exit 1
}

usage()
{
    cat <<EOF
Usage: $0 [-t CASE]...

  -t, --test CASE  Run one case name or pattern; may be repeated
  --file-rules    Use the file loader instead of the PostgreSQL rule catalog
  --check-planning-time
                   Compare native (empty DSL library) and equal-count replacements per SQL
                   Trace each in-scope replacement separately after timing (no execution)
                   DSL_E2E_PLANNING_HELPERS=on includes shared prerequisites from subset tests
                   DSL_E2E_NATIVE_DPHYPER=on enables DPHyper for the native baseline
                   DSL_E2E_DSL_DPHYPER=off keeps native join enumeration for DSL replacements
                   DSL_E2E_PLANNING_POLICY selects a policy file in the policy directory
  --suite NAME    Run an isolated fixture library under e2e/suites/NAME
  -x, --disable-xform XFORM
                   Disable one native xform in every state; may be repeated
  --disable-semantic-xforms AUDIT_JSON
                   Disable audited semantic rewrites; require ORCA plans and enable native xform tracing
  --capture-native-instances
                   Save plans from passing SQL cases for offline proofs without invoking RuleSolver
  --draft-native-route N
                   Draft source/target assertions for replacement route N in ARTIFACT_DIR/*.routes.json
  --check-native-instances
                   Kernel-check expected captured source/target occurrences (RuleSolver/Rocq required)
                   DSL_NATIVE_JOBS sets proof workers (default 1). Replay saved proofs with
                   python3 test/dsl/native_batch.py ARTIFACT_DIR -j N
                   Add -t 'CASE_GLOB' or --failed for a partial replay under ARTIFACT_DIR/replay/
  -h, --help       Show this help
EOF
}

SELECTED_CASES="${DSL_E2E_CASES:-}"
DISABLED_XFORMS=()
AUDIT_ARGS=()
NATIVE_CHECK_ARGS=()
SUITE=""
RUNNER=run_e2e_cases.py
FILE_RULES=0
while (( $# > 0 )); do
    case "$1" in
        --file-rules)
            FILE_RULES=1
            shift
            ;;
        --check-planning-time)
            RUNNER=check_planning_time.py
            shift
            ;;
        --suite)
            (( $# >= 2 )) || fail "$1 requires a suite name"
            [[ "$2" =~ ^[a-zA-Z0-9_]+$ ]] || fail "invalid suite name: $2"
            [[ -z "$SUITE" ]] || fail "only one suite can be selected"
            SUITE="$2"
            shift 2
            ;;
        -t|--test)
            (( $# >= 2 )) || fail "$1 requires a case name or pattern"
            if [[ -n "$SELECTED_CASES" ]]; then
                SELECTED_CASES+=",$2"
            else
                SELECTED_CASES="$2"
            fi
            shift 2
            ;;
        -x|--disable-xform)
            (( $# >= 2 )) || fail "$1 requires an xform name"
            DISABLED_XFORMS+=("$2")
            shift 2
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        --disable-semantic-xforms)
            (( $# >= 2 )) || fail "$1 requires a runtime coverage.json"
            [[ -r "$2" ]] || fail "runtime audit not found: $2"
            AUDIT_ARGS=(--disable-semantic-xforms "$2")
            shift 2
            ;;
        --draft-native-route)
            (( $# >= 2 )) || fail "$1 requires a positive route sequence"
            NATIVE_CHECK_ARGS+=("$1" "$2")
            shift 2
            ;;
        --check-native-instances|--capture-native-instances)
            NATIVE_CHECK_ARGS+=("$1")
            shift
            ;;
        *)
            fail "unknown argument: $1"
            ;;
    esac
done

if [[ "$RUNNER" == check_planning_time.py ]]; then
    [[ -z "$SUITE" && ${#DISABLED_XFORMS[@]} == 0 && ${#AUDIT_ARGS[@]} == 0 && ${#NATIVE_CHECK_ARGS[@]} == 0 ]] ||
        fail "--check-planning-time accepts only -t selectors"
    RULE_FILE="$REPLACEMENT_RULE_FILE"
    REPLACEMENT_RULE_FILE=""
fi

if [[ -n "$SUITE" ]]; then
    SUITE_DIR="$SCRIPT_DIR/e2e/suites/$SUITE"
    RULE_FILE="$SUITE_DIR/rules"
    REPLACEMENT_RULE_FILE=""
    SQL_DIR="$SUITE_DIR/sql"
    EXPECT_DIR="$SUITE_DIR/expect"
    POLICY_DIR="$SUITE_DIR"
    RESULT_DIR="$RESULT_DIR/$SUITE"
    DIFF_DIR="$DIFF_DIR/$SUITE"
    ARTIFACT_DIR="$ARTIFACT_DIR/$SUITE"
fi

if [[ -z "$PG_CONFIG" || ! -x "$PG_CONFIG" ]]; then
    fail "PG_CONFIG must point to an executable pg_config"
fi
if [[ ! -r "$RULE_FILE" ]]; then
    fail "rule fixture not found: $RULE_FILE"
fi
if [[ -n "$REPLACEMENT_RULE_FILE" && ! -r "$REPLACEMENT_RULE_FILE" ]]; then
    fail "ORCA replacement rule fixture not found: $REPLACEMENT_RULE_FILE"
fi
if [[ ! "$PORT" =~ ^[0-9]+$ ]] || (( PORT < 1 || PORT > 65535 )); then
    fail "DSL_E2E_PORT must be an integer between 1 and 65535"
fi

export PG_CONFIG
PG_BINDIR="$($PG_CONFIG --bindir)"
for program in initdb pg_ctl psql; do
    if [[ ! -x "$PG_BINDIR/$program" ]]; then
        fail "required PostgreSQL program not found: $PG_BINDIR/$program"
    fi
done

mkdir -p "$ARTIFACT_DIR" "$RESULT_DIR" "$DIFF_DIR"
DSL_E2E_ROOT="$(mktemp -d "${DSL_E2E_TMPDIR:-${TMPDIR:-/tmp}}/pgorca-dsl-e2e.XXXXXX")"
DATA_DIR="$DSL_E2E_ROOT/data"
SOCKET_DIR="$DSL_E2E_ROOT/socket"
RULE_BUNDLE="$DSL_E2E_ROOT/e2e.rules"
SERVER_LOG="$ARTIFACT_DIR/postgresql.log"
SERVER_START_ATTEMPTED=0
mkdir -p "$SOCKET_DIR"
: >"$SERVER_LOG"

# The file bundle remains available to identity probes and syntax fixtures.
RULE_FILES=("$RULE_FILE")
if [[ -n "$REPLACEMENT_RULE_FILE" ]]; then
    RULE_FILES+=("$REPLACEMENT_RULE_FILE")
fi
awk 'FNR == 1 && NR != 1 { print "" } { print }' "${RULE_FILES[@]}" >"$RULE_BUNDLE"

cleanup()
{
    # pg_ctl may time out while the postmaster is still starting.
    if [[ $SERVER_START_ATTEMPTED -eq 1 ]] && ! "$PG_BINDIR/pg_ctl" -D "$DATA_DIR" stop -m fast >/dev/null; then
        echo "Could not confirm PostgreSQL stopped. Preserving $DSL_E2E_ROOT" >&2
        exit 1
    fi
    if [[ "${DSL_E2E_KEEP_TMP:-0}" = "1" ]]; then
        echo "Preserving DSL E2E temporary directory: $DSL_E2E_ROOT" >&2
    else
        rm -rf -- "$DSL_E2E_ROOT"
    fi
}
trap cleanup EXIT

"$PG_BINDIR/initdb" -D "$DATA_DIR" --no-locale --encoding=UTF8 --auth=trust \
    >"$ARTIFACT_DIR/initdb.log"

SERVER_START_ATTEMPTED=1
MONSOON_DSL_RULES="$RULE_BUNDLE" \
    "$PG_BINDIR/pg_ctl" -D "$DATA_DIR" -l "$SERVER_LOG" \
    -o "-c listen_addresses='' -c logging_collector=off -k $SOCKET_DIR -p $PORT" \
    start

PSQL=(
    "$PG_BINDIR/psql"
    -X
    -v ON_ERROR_STOP=1
    -h "$SOCKET_DIR"
    -p "$PORT"
    -d postgres
)

"${PSQL[@]}" -q -f "$SQL_DIR/_setup.sql"

# Stock PostgreSQL has no rule catalog. The fork must also refresh cached plans.
if [[ -z "$SUITE$SELECTED_CASES" && -f "$($PG_CONFIG --includedir-server)/catalog/pg_orca_rule.h" ]]; then
    rules="$SCRIPT_DIR/rules/orca_replacements.rules"
    log="$ARTIFACT_DIR/rule_catalog.log"
    PATH="$PG_BINDIR:$PATH" PGHOST="$SOCKET_DIR" PGPORT="$PORT" PGDATABASE=postgres \
        "${PSQL[@]}" -qAt -v split="$(grep -m1 '^Filter<And(' "$rules")" \
        -v distinct="$(grep -m1 '^Proj\*<.*(Proj\*<' "$rules")" \
        -f "$SCRIPT_DIR/rule_catalog.sql" >"$log" 2>&1 || fail "see $log"
    awk '/^[a-z]+$/ {print; planned=applied=0}
         /"kind":"application".*"status":"applied"/ && !applied++ {print "applied"}
         /"kind":"optimizer_progress"/ && !planned++ {print "planned"}
         /^[0-9]+$/ {print}' "$log" > "$RESULT_DIR/rule_catalog.output"
    diff -u "$SCRIPT_DIR/rule_catalog.expect" "$RESULT_DIR/rule_catalog.output" \
        > "$DIFF_DIR/rule_catalog.diff" || fail "see $DIFF_DIR/rule_catalog.diff and $log"
    if "${PSQL[@]}" -q -c "LOAD 'pg_orca'; INSERT RULE 'broken' AS 'invalid'" >>"$log" 2>&1 ||
        ! grep -q 'invalid DSL rule' "$log"; then
        fail "expected invalid catalog rule rejection, see $log"
    fi
fi

CASE_ARGS=()
if [[ -n "$SELECTED_CASES" ]]; then
    CASE_ARGS=(--cases "$SELECTED_CASES")
fi
for xform in "${DISABLED_XFORMS[@]}"; do
    CASE_ARGS+=(--disable-xform "$xform")
done

if [[ "$FILE_RULES" = 0 && -z "$SUITE${DSL_RULE_FILE:-}${DSL_REPLACEMENT_RULE_FILE:-}" &&
      -f "$($PG_CONFIG --includedir-server)/catalog/pg_orca_rule.h" ]]; then
    seed_args=()
    if [[ "$RUNNER" = run_e2e_cases.py ]]; then
        seed_args+=(--framework)
    fi
    PGHOST="$SOCKET_DIR" PGPORT="$PORT" PGDATABASE=postgres \
        python3 "$SCRIPT_DIR/load_rule_catalog.py" --psql "$PG_BINDIR/psql" "${seed_args[@]}"
    export DSL_E2E_CATALOG=1
    export PGOPTIONS="${PGOPTIONS:-} -c pg_orca.use_rule_catalog=on"
else
    export DSL_E2E_CATALOG=0
    export PGOPTIONS="${PGOPTIONS:-} -c pg_orca.use_rule_catalog=off"
fi

DSL_E2E_BUNDLE="$RULE_BUNDLE" python3 "$SCRIPT_DIR/$RUNNER" \
    --psql "$PG_BINDIR/psql" \
    --host "$SOCKET_DIR" \
    --port "$PORT" \
    --sql-dir "$SQL_DIR" \
    --expect-dir "$EXPECT_DIR" \
    --policy-dir "$POLICY_DIR" \
    --result-dir "$RESULT_DIR" \
    --diff-dir "$DIFF_DIR" \
    --artifact-dir "$ARTIFACT_DIR" \
    "${AUDIT_ARGS[@]}" \
    "${NATIVE_CHECK_ARGS[@]}" \
    "${CASE_ARGS[@]}"

echo "Actual output: $RESULT_DIR"
echo "Diffs: $DIFF_DIR"
echo "Detailed artifacts: $ARTIFACT_DIR"
