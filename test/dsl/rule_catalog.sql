-- Run only in e2e.sh's private database. Start with its file library.
LOAD 'pg_orca';
CREATE TABLE catalog_test(i int, j int);
INSERT INTO catalog_test VALUES (1,2),(2,3),(3,4);
SET pg_orca.enable_orca = on;
SET pg_orca.enable_dsl_rule = on;
SET pg_orca.use_rule_catalog = on;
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
SET pg_orca.use_rule_catalog = off;
DROP TABLE catalog_test;
