-- Run with psql -X -v ON_ERROR_STOP=1. Recovery must use the same backend.
BEGIN;
LOAD 'pg_orca';
SET LOCAL pg_orca.enable_orca = on;
SET LOCAL pg_orca.enable_dsl_rule = off;
SET LOCAL pg_orca.dsl_only_xforms = ' CXformUnion2UnionAll, , CXformUnion2UnionAll ';
CREATE TEMP TABLE suppression_input(k int);
DO $probe$
DECLARE
  invalid text;
  plan json;
BEGIN
  EXECUTE 'EXPLAIN SELECT k FROM suppression_input';
  FOREACH invalid IN ARRAY ARRAY['BadName', 'CXformDSLRule_FullJoin'] LOOP
    BEGIN
      PERFORM set_config('pg_orca.dsl_only_xforms', 'CXformGet2TableScan,' || invalid, true);
      EXECUTE 'EXPLAIN SELECT k FROM suppression_input';
      RAISE EXCEPTION 'accepted invalid suppression %', invalid;
    EXCEPTION WHEN invalid_parameter_value THEN
      IF position('pg_orca.dsl_only_xforms' IN SQLERRM) = 0 THEN
        RAISE;
      END IF;
    END;
    -- Subtransaction rollback restores the previous list. A partially
    -- published mask would still disable this table's only scan.
    EXECUTE 'EXPLAIN (FORMAT JSON) SELECT k FROM suppression_input' INTO plan;
    IF plan->0->>'Optimizer' IS DISTINCT FROM 'pg_orca' THEN
      RAISE EXCEPTION 'ORCA did not recover after %', invalid;
    END IF;
  END LOOP;
END
$probe$;
ROLLBACK;
