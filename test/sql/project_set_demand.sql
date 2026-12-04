LOAD 'pg_orca';
SET pg_orca.enable_orca = on;
CREATE TABLE project_set_input(v integer NOT NULL);
INSERT INTO project_set_input VALUES (10), (20);
\pset format unaligned
\pset tuples_only on
-- The upper scalar is demanded only for rows emitted by the lower ProjectSet.
EXPLAIN (COSTS OFF)
SELECT v, expanded, 1 / (v - v)
FROM (SELECT v, generate_series(1, v - v) AS expanded FROM project_set_input) s;
SELECT v, expanded, 1 / (v - v)
FROM (SELECT v, generate_series(1, v - v) AS expanded FROM project_set_input) s;
-- A scalar in the same target list is evaluated even on the empty round.
SELECT v, generate_series(1, v - v), 1 / (v - v) FROM project_set_input;
DROP TABLE project_set_input;
