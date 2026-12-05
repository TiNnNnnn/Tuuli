CREATE EXTENSION IF NOT EXISTS pg_orca;
CREATE FUNCTION dsl_span_values(integer, integer) RETURNS SETOF integer
LANGUAGE sql IMMUTABLE STRICT AS 'SELECT generate_series($1,$2)';
CREATE OPERATOR #~# (FUNCTION = dsl_span_values, LEFTARG = integer, RIGHTARG = integer);
CREATE FUNCTION dsl_span_flags(integer, integer) RETURNS SETOF boolean
LANGUAGE sql IMMUTABLE STRICT AS 'SELECT v % 2 = 0 FROM generate_series($1,$2) v';
CREATE OPERATOR #?# (FUNCTION = dsl_span_flags, LEFTARG = integer, RIGHTARG = integer);
CREATE TABLE dsl_srf_bounds(lo int, hi int);
INSERT INTO dsl_srf_bounds VALUES (1,2),(3,3),(4,2),(NULL,2);
ANALYZE dsl_srf_bounds;
CREATE TABLE dsl_empty_bounds(lo int, hi int);
INSERT INTO dsl_empty_bounds VALUES (4,2),(NULL,2);

CREATE TABLE dsl_extreme_bounds(lo int, hi int);
INSERT INTO dsl_extreme_bounds VALUES (2147483647,2147483647);
ANALYZE dsl_extreme_bounds;
