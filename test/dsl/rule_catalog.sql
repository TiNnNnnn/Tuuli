-- The server has a file library, but the default catalog starts empty.
LOAD 'pg_orca';
SHOW pg_orca.use_rule_catalog;
-- Only aliases are removed. Changing the expression or grouping metadata is useful.
DO $$
DECLARE
    rule text;
    detail text;
BEGIN
    FOREACH rule IN ARRAY ARRAY[
        'Filter<p0 a0>(Input<t0>)|Filter<p0 a0>(Input<t0>)|',
        'Filter<p0 a0>(Input<t0>)|Filter<p1 a1>(Input<t1>)|t1 := t0;a1 := a0;p1 := p0',
        'Filter<p0 a0>(Input<t0>)|Filter<p2 a0>(Input<t0>)|p1 := p0;p2 := p1',
        'Filter<Not(p0) a0>(Input<t0>)|Filter<Not(p0) a0>(Input<t0>)|'
    ] LOOP
        BEGIN
            EXECUTE format('INSERT RULE ''identity'' AS %L', rule);
            RAISE EXCEPTION 'accepted an unchanged rule';
        EXCEPTION WHEN invalid_parameter_value THEN
            GET STACKED DIAGNOSTICS detail = PG_EXCEPTION_DETAIL;
            IF detail IS NULL OR detail NOT LIKE '%identical after resolving symbol bindings%' THEN
                RAISE;
            END IF;
        END;
    END LOOP;
END
$$;
BEGIN;
INSERT RULE 'double_not' AS 'Filter<Not(Not(p0)) a0>(Input<t0>)|Filter<p0 a0>(Input<t0>)|';
INSERT RULE 'swap' AS 'InnerJoin<p0 a0 a1>(Input<t0>,Input<t1>)|InnerJoin<p0 a1 a0>(Input<t1>,Input<t0>)|';
INSERT RULE 'minimal' AS 'Proj*<a0 s0>(Input<t0>)|Proj*<a0 s0>(Input<t0>)|AttrsSub(a0,t0);MinimalGrouping(a0,s0)';
ROLLBACK;
CREATE TABLE catalog_test(i int, j int);
INSERT INTO catalog_test VALUES (1,2),(2,3),(3,4);
SET pg_orca.enable_orca = on;
SET pg_orca.enable_dsl_rule = on;
SET pg_orca.trace_dsl_rule = on;
SET client_min_messages = log;
PREPARE catalog_query AS SELECT i FROM catalog_test WHERE i > 1 AND j < 4;
\echo empty
EXECUTE catalog_query;

INSERT RULE 'split' AS :'split';
SET pg_orca.enable_orca = off;
SELECT id FROM pg_catalog.pg_orca_rule WHERE rule_name = 'split' \gset
SET pg_orca.enable_orca = on;
\echo inserted
EXECUTE catalog_query;

BEGIN;
SET LOCAL pg_orca.enable_dsl_rule = off;
\echo paused
EXECUTE catalog_query;
ROLLBACK;
\echo resumed
EXECUTE catalog_query;

BEGIN;
UPDATE RULE :id AS :'distinct';
\echo updated
EXECUTE catalog_query;
ROLLBACK;
\echo restored
EXECUTE catalog_query;

-- A separate backend with no LOAD must invalidate the prepared plan too.
\! psql -Xq -v ON_ERROR_STOP=1 -c "UPDATE pg_catalog.pg_orca_rule SET is_enabled=false WHERE rule_name='split'"
\echo disabled
EXECUTE catalog_query;
UPDATE pg_catalog.pg_orca_rule SET is_enabled=true WHERE id = :id;
\echo enabled
EXECUTE catalog_query;
DELETE RULE :id;
\echo deleted
EXECUTE catalog_query;
BEGIN;
SET LOCAL pg_orca.use_rule_catalog = off;
\echo file
EXECUTE catalog_query;
ROLLBACK;
\echo catalog
EXECUTE catalog_query;
DROP TABLE catalog_test;
