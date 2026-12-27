CREATE EXTENSION IF NOT EXISTS pg_orca;

CREATE TABLE dsl_insub_outer(id int PRIMARY KEY, v int NOT NULL);
CREATE TABLE dsl_insub_inner(id int PRIMARY KEY);
INSERT INTO dsl_insub_outer VALUES (1,10),(2,20),(3,30);
INSERT INTO dsl_insub_inner VALUES (1),(3);

-- This operator shares the equality spelling but permits several keys to match.
CREATE SCHEMA dsl_nonkey;
CREATE OPERATOR dsl_nonkey.= (
    LEFTARG = int, RIGHTARG = int, FUNCTION = pg_catalog.int4le
);

CREATE SEQUENCE dsl_compute_sequence;

CREATE FUNCTION dsl_next_token(int, int) RETURNS bigint
LANGUAGE plpgsql VOLATILE STRICT AS $$
BEGIN
    RETURN nextval('dsl_compute_sequence');
END
$$;
CREATE OPERATOR <#> (
    LEFTARG = int, RIGHTARG = int, FUNCTION = dsl_next_token
);

CREATE FUNCTION dsl_stable_token(int, int) RETURNS int
LANGUAGE plpgsql STABLE STRICT AS $$
BEGIN
    RETURN pg_backend_pid();
END
$$;
CREATE OPERATOR <##> (
    LEFTARG = int, RIGHTARG = int, FUNCTION = dsl_stable_token
);

CREATE FUNCTION dsl_next_flag(int, int) RETURNS boolean
LANGUAGE plpgsql VOLATILE STRICT AS $$
BEGIN
    RETURN nextval('dsl_compute_sequence') % 2 = 0;
END
$$;
CREATE OPERATOR #=# (
    LEFTARG = int, RIGHTARG = int, FUNCTION = dsl_next_flag
);

-- Statement-local effects make DSL off/on comparable without resetting a sequence.
CREATE FUNCTION dsl_statement_flag(int, int) RETURNS boolean
LANGUAGE plpgsql VOLATILE STRICT AS $$
DECLARE
    calls int := COALESCE(NULLIF(current_setting('dsl_test.flag_calls', true), ''), '0')::int + 1;
BEGIN
    PERFORM set_config('dsl_test.flag_calls', calls::text, true);
    RETURN calls % 2 = 0;
END
$$;
CREATE OPERATOR #?= (
    LEFTARG = int, RIGHTARG = int, FUNCTION = dsl_statement_flag
);

CREATE FUNCTION dsl_statement_flag_calls() RETURNS int
LANGUAGE plpgsql VOLATILE AS $$
BEGIN
    RETURN COALESCE(NULLIF(current_setting('dsl_test.flag_calls', true), ''), '0')::int;
END
$$;

CREATE FUNCTION dsl_cast_token(int) RETURNS uuid
LANGUAGE plpgsql VOLATILE STRICT AS $$
BEGIN
    RETURN lpad(nextval('dsl_compute_sequence')::text, 32, '0')::uuid;
END
$$;
CREATE CAST (int AS uuid) WITH FUNCTION dsl_cast_token(int) AS IMPLICIT;

CREATE FUNCTION dsl_cast_stable_token(bigint) RETURNS uuid
LANGUAGE plpgsql STABLE STRICT AS $$
BEGIN
    RETURN lpad(pg_backend_pid()::text, 32, '0')::uuid;
END
$$;
CREATE CAST (bigint AS uuid) WITH FUNCTION dsl_cast_stable_token(bigint) AS IMPLICIT;

CREATE FUNCTION dsl_cast_null_flag(bigint) RETURNS boolean
LANGUAGE plpgsql IMMUTABLE CALLED ON NULL INPUT AS $$
BEGIN
    RETURN $1 IS NULL;
END
$$;
CREATE CAST (bigint AS boolean) WITH FUNCTION dsl_cast_null_flag(bigint) AS IMPLICIT;

CREATE FUNCTION dsl_cast_strict_flag(smallint) RETURNS boolean
LANGUAGE plpgsql IMMUTABLE STRICT AS $$
BEGIN
    RETURN $1 = 1;
END
$$;
CREATE CAST (smallint AS boolean) WITH FUNCTION dsl_cast_strict_flag(smallint) AS IMPLICIT;

CREATE TABLE dsl_cast_text(id int PRIMARY KEY, value text NOT NULL);
INSERT INTO dsl_cast_text VALUES (1,'one'),(3,'three');

CREATE TABLE dsl_cast_safety(id int PRIMARY KEY, s smallint, v bigint, value text);
INSERT INTO dsl_cast_safety VALUES
    (1,-32768,9223372036854775807,'not an integer'),
    (2,32767,42,'42'),
    (3,NULL,NULL,NULL);

-- Real type I/O metadata, without changing any built-in function or cast.
-- The implementations are pure; volatility declarations test whether the
-- optimizer respects the catalog contract, not an observed side effect.
DO $$
DECLARE spec record;
BEGIN
    FOR spec IN SELECT * FROM (VALUES
        ('dsl_io_input','VOLATILE','IMMUTABLE'),
        ('dsl_io_output','IMMUTABLE','VOLATILE'),
        ('dsl_io_stable','STABLE','STABLE')
    ) AS types(name, input_stability, output_stability)
    LOOP
        EXECUTE format('CREATE TYPE %I', spec.name);
        EXECUTE format('CREATE FUNCTION %I(cstring) RETURNS %I LANGUAGE internal %s STRICT AS %L',
            spec.name || '_in', spec.name, spec.input_stability, 'int4in');
        EXECUTE format('CREATE FUNCTION %I(%I) RETURNS cstring LANGUAGE internal %s STRICT AS %L',
            spec.name || '_out', spec.name, spec.output_stability, 'int4out');
        EXECUTE format('CREATE TYPE %I (INPUT=%I, OUTPUT=%I, INTERNALLENGTH=4, PASSEDBYVALUE, ALIGNMENT=int4)',
            spec.name, spec.name || '_in', spec.name || '_out');
    END LOOP;
END
$$;
CREATE TABLE dsl_io_values(source_text text, source_output dsl_io_output, source_stable dsl_io_stable);
INSERT INTO dsl_io_values VALUES ('1','1','1'),('2','2','2'),('3','3','3');

CREATE TABLE dsl_correlated_exists(k int, payload int NOT NULL);
INSERT INTO dsl_correlated_exists VALUES (1,10),(NULL,20),(2,30);

CREATE TABLE dsl_agg_outer(g int, v int);
CREATE TABLE dsl_exists_inner(x int);
INSERT INTO dsl_agg_outer VALUES (1,10),(1,20),(2,NULL),(3,5);
INSERT INTO dsl_exists_inner VALUES (5),(20);

CREATE TABLE dsl_compute_group(label varchar(10) NOT NULL);
INSERT INTO dsl_compute_group VALUES ('a'),('delta'),('delta');

CREATE TABLE dsl_dqa(empno int PRIMARY KEY, deptno int NOT NULL);
INSERT INTO dsl_dqa VALUES (1,10),(2,10),(3,20);

CREATE TABLE dsl_fd_numeric(empno int PRIMARY KEY, deptno numeric, day_key date);
INSERT INTO dsl_fd_numeric VALUES
    (1,1.00,'2024-01-01'), (2,1.0,'2024-01-01'), (3,'NaN','2024-01-02'),
    (4,'Infinity','infinity'), (5,'-Infinity','-infinity'), (6,NULL,NULL),
    (7,-123456789012345678901234567890.01,NULL);

CREATE TABLE dsl_fd_ts(empno int PRIMARY KEY, stamp_key timestamp);
INSERT INTO dsl_fd_ts SELECT empno, day_key FROM dsl_fd_numeric;
INSERT INTO dsl_fd_ts VALUES (8,'2000-01-01 00:00:00.123456');
CREATE TABLE dsl_fd_document(empno int PRIMARY KEY, doc_key jsonb);
INSERT INTO dsl_fd_document VALUES (1,'[8]'),(2,'[12]'),(3,NULL);

CREATE TABLE dsl_fk_parent(id int PRIMARY KEY, payload int NOT NULL);
CREATE TABLE dsl_notin_tag(id int PRIMARY KEY);
CREATE TABLE dsl_fk_child(
    id int PRIMARY KEY,
    parent_id int NOT NULL REFERENCES dsl_fk_parent(id));
CREATE TABLE dsl_fk_nullable_child(
    id int PRIMARY KEY,
    parent_id int REFERENCES dsl_fk_parent(id));
INSERT INTO dsl_fk_parent VALUES (10,100),(20,200);
INSERT INTO dsl_notin_tag VALUES (1),(2),(3);
INSERT INTO dsl_fk_child VALUES (1,10),(2,10),(3,20);
INSERT INTO dsl_fk_nullable_child VALUES (1,10),(2,NULL);

CREATE TABLE dsl_numeric_fk_parent(k numeric PRIMARY KEY);
CREATE TABLE dsl_numeric_fk_child(id int PRIMARY KEY, k numeric NOT NULL REFERENCES dsl_numeric_fk_parent(k));
INSERT INTO dsl_numeric_fk_parent VALUES (10.00);
INSERT INTO dsl_numeric_fk_child VALUES (1, 10.0);

CREATE TABLE dsl_composite_fk_parent(
    k1 int,
    k2 int,
    payload int NOT NULL,
    PRIMARY KEY (k1, k2));
CREATE TABLE dsl_composite_fk_child(
    id int PRIMARY KEY,
    k1 int,
    k2 int,
    FOREIGN KEY (k1, k2) REFERENCES dsl_composite_fk_parent(k1, k2));
INSERT INTO dsl_composite_fk_parent VALUES (10,100,1),(10,400,1),(20,200,2);
INSERT INTO dsl_composite_fk_child VALUES
    (1,10,100),(2,10,100),(3,20,200),(4,NULL,NULL);

CREATE TABLE dsl_eq_left(k int NOT NULL);
CREATE TABLE dsl_eq_right(k int NOT NULL);
CREATE TABLE dsl_eq_empty_pair_left(a int, b int);
INSERT INTO dsl_eq_left VALUES (1),(1),(2),(3);
INSERT INTO dsl_eq_right VALUES (1),(2),(2),(4);

CREATE TABLE dsl_nullable_unique(a int UNIQUE);
INSERT INTO dsl_nullable_unique VALUES (NULL),(NULL),(1),(2);
CREATE TABLE dsl_nullable_composite_unique(a int NOT NULL, b int, UNIQUE(a,b));
INSERT INTO dsl_nullable_composite_unique VALUES (1,NULL),(1,NULL),(1,2),(2,3);
CREATE TABLE dsl_nulls_not_distinct_unique(a int UNIQUE NULLS NOT DISTINCT);
INSERT INTO dsl_nulls_not_distinct_unique VALUES (NULL),(1),(2);

CREATE TABLE dsl_loj_outer(k int NOT NULL);
CREATE TABLE dsl_loj_inner(k int NOT NULL);
INSERT INTO dsl_loj_outer VALUES (1),(3000);
INSERT INTO dsl_loj_inner SELECT generate_series(1, 2000);

CREATE TABLE dsl_typed_join_left(k int, label varchar(10), amount numeric(6,2), flag boolean);
CREATE TABLE dsl_typed_join_right(k int, label varchar(12), amount numeric(7,2), flag boolean);
INSERT INTO dsl_typed_join_left VALUES
    (1,'left',1.25,true),(2,'orphan',-2.50,false),(NULL,'null-left',3.00,NULL);
INSERT INTO dsl_typed_join_right VALUES
    (1,'match',12.34,false),(1,'match',12.34,false),
    (3,'right-only',9.00,true),(NULL,'null-right',4.50,NULL);

CREATE TABLE dsl_eq_pair_left(a int, b int);
CREATE TABLE dsl_eq_pair_right(a int, b int);
INSERT INTO dsl_eq_pair_left VALUES
    (1,1),(1,1),(1,2),(2,2),(2,NULL),(NULL,3);
INSERT INTO dsl_eq_pair_right VALUES
    (1,1),(1,1),(2,2),(2,NULL),(NULL,3);

CREATE TABLE dsl_bag_pair_left(a int, b int);
CREATE TABLE dsl_bag_pair_right(a int, b int);
INSERT INTO dsl_bag_pair_left VALUES
    (1,1),(1,1),(1,1),(1,2),(2,2),(2,2),(2,NULL),(NULL,3);
INSERT INTO dsl_bag_pair_right VALUES
    (1,1),(1,1),(2,2),(2,2),(2,2),(2,NULL),(NULL,3);

CREATE TABLE dsl_notin_outer(case_id int PRIMARY KEY, set_id int, x int);
CREATE TABLE dsl_notin_inner(set_id int, y int);
INSERT INTO dsl_notin_outer VALUES
    (1,1,NULL),
    (2,1,1),
    (3,2,1),
    (4,3,1),
    (5,4,1),
    (6,4,NULL);
INSERT INTO dsl_notin_inner VALUES
    (2,1),(2,2),
    (3,2),(3,NULL),
    (4,2),(4,3);

CREATE TABLE dsl_residual_outer(id int PRIMARY KEY, status int);
CREATE TABLE dsl_residual_inner(id int, tag int, PRIMARY KEY(id,tag));
INSERT INTO dsl_residual_outer SELECT i,i%2 FROM generate_series(1,1024) AS i;
INSERT INTO dsl_residual_inner
SELECT i,tag FROM generate_series(1,1024) AS i
CROSS JOIN generate_series(1,4) AS tag WHERE i%5<>0;

CREATE TABLE dsl_fractional_nullable_ndv(k int);
INSERT INTO dsl_fractional_nullable_ndv VALUES
    (NULL),(NULL),(0),(1),(2),(3),(4),(5);

CREATE TABLE dsl_window_partitions(id int PRIMARY KEY, k int, seq int, payload int);
INSERT INTO dsl_window_partitions VALUES
    (1,1,1,NULL), (2,1,2,-5), (3,1,3,8),
    (4,2,1,-3), (5,2,2,-2), (6,3,1,NULL), (7,3,2,NULL), (8,NULL,1,100);

ANALYZE;

DO $$ BEGIN
    IF NOT EXISTS (SELECT 1 FROM pg_stats
                   WHERE tablename='dsl_fractional_nullable_ndv' AND attname='k'
                     AND n_distinct=-0.75 AND null_frac=0.25) THEN
        RAISE EXCEPTION 'fractional nullable NDV fixture statistics differ';
    END IF;
END $$;

-- An explicit, nondefault sort order whose comparison can raise a SQL error.
CREATE FUNCTION dsl_throw_cmp(integer, integer) RETURNS integer
LANGUAGE plpgsql IMMUTABLE STRICT AS $$ BEGIN RAISE division_by_zero; END; $$;
CREATE FUNCTION dsl_throw_lt(integer, integer) RETURNS boolean
LANGUAGE sql IMMUTABLE STRICT AS 'SELECT dsl_throw_cmp($1,$2) < 0';
CREATE OPERATOR <^ (FUNCTION = dsl_throw_lt, LEFTARG = integer, RIGHTARG = integer);
CREATE OPERATOR CLASS dsl_throw_ops FOR TYPE integer USING btree AS
    OPERATOR 1 <^, OPERATOR 3 =, FUNCTION 1 dsl_throw_cmp(integer, integer);

CREATE TABLE dsl_notin_pairs(a int, b int);
INSERT INTO dsl_notin_pairs VALUES (1,1),(1,2),(1,2),(1,2),(1,2),(NULL,2),(1,NULL);

CREATE TABLE dsl_notin_reprobe(a int, b int);
INSERT INTO dsl_notin_reprobe VALUES (1,2),(1,2);
ANALYZE dsl_notin_reprobe;

CREATE TABLE dsl_hash_collision_left(k bigint);
CREATE TABLE dsl_hash_collision_right(k bigint);
INSERT INTO dsl_hash_collision_left VALUES (0),(0),(1),(NULL);
INSERT INTO dsl_hash_collision_right VALUES (0),(0),(4294967297),(4294967296),(NULL);

CREATE FUNCTION dsl_span_values(integer, integer) RETURNS SETOF integer
LANGUAGE sql IMMUTABLE STRICT AS 'SELECT generate_series($1,$2)';
CREATE OPERATOR #~# (FUNCTION = dsl_span_values, LEFTARG = integer, RIGHTARG = integer);
CREATE FUNCTION dsl_span_flags(integer, integer) RETURNS SETOF boolean
LANGUAGE sql IMMUTABLE STRICT AS 'SELECT v % 2 = 0 FROM generate_series($1,$2) v';
CREATE OPERATOR #?# (FUNCTION = dsl_span_flags, LEFTARG = integer, RIGHTARG = integer);
CREATE TABLE dsl_srf_bounds(lo int, hi int);
INSERT INTO dsl_srf_bounds VALUES (1,2),(3,3),(4,2),(NULL,2);
ANALYZE dsl_srf_bounds;

CREATE TABLE dsl_integer_width(id int PRIMARY KEY, v bigint);
INSERT INTO dsl_integer_width VALUES (1,-2147483649),(2,2147483648),(3,NULL);

CREATE TABLE dsl_fd_value(empno int PRIMARY KEY, clock_key time(3), uuid_key uuid);
INSERT INTO dsl_fd_value VALUES
    (1,'00:00','00000000-0000-0000-0000-000000000000'),
    (2,'12:34:56.1236','80000000-0000-0000-0000-000000000001'),
    (3,NULL,NULL),
    (4,'24:00','ffffffff-ffff-ffff-ffff-ffffffffffff'),
    (5,'00:00','00000000-0000-0000-0000-000000000000');

CREATE TABLE dsl_fd_zone(zone_key timetz(3) PRIMARY KEY, absolute_key timestamptz(3), id int);
INSERT INTO dsl_fd_zone VALUES
    ('10:00:00.1236+02', '2024-03-31 01:59:59.1236+01', 1),
    ('08:00:00.124+00', '2024-03-31 00:59:59.124+00', 2),
    ('00:00+01', NULL, 3),
    ('24:00-01', 'infinity', 4),
    ('23:00-02', '-infinity', 5);

CREATE TABLE dsl_fd_fixed(narrow real PRIMARY KEY, wide double precision, hw macaddr, amount money, id int);
INSERT INTO dsl_fd_fixed VALUES
    ('-Infinity', 'Infinity', '00:00:00:00:00:00', 0, 1),
    ('-0', '0', '80:00:00:00:00:01', -1.23, 2),
    ('1e-45', '-0', NULL, NULL, 3),
    ('Infinity', '5e-324', '01:00:00:00:00:00', 42.75, 4),
    ('NaN', 'NaN', 'ff:ff:ff:ff:ff:ff', 42.75, 5);

CREATE TABLE dsl_fd_binary(coded varbit(12) PRIMARY KEY, payload bytea, fixed_key bit(9), id int);
INSERT INTO dsl_fd_binary VALUES
    (B'', decode('', 'hex'), NULL, 1),
    (B'0', decode('00', 'hex'), B'000000000', 2),
    (B'00', decode('0080ff', 'hex'), B'000000001', 3),
    (B'000000000', decode('0080ff00', 'hex'), B'100000000', 4),
    (B'1', NULL, B'111111111', 5);

CREATE TABLE dsl_fd_network(addr inet PRIMARY KEY, prefix cidr, id int);
INSERT INTO dsl_fd_network VALUES
    ('203.0.113.9/0', '0.0.0.0/0', 1),
    ('192.0.2.255/24', '192.0.2.0/24', 2),
    ('192.0.2.1/24', NULL, 3),
    ('192.0.2.0/25', '192.0.2.0/25', 4),
    ('::ffff:192.0.2.1/128', '::/0', 5),
    ('::1/0', '2001:db8::/64', 6);

CREATE TABLE dsl_fd_structured(items int4[] PRIMARY KEY, span int4range, label name, id int);
INSERT INTO dsl_fd_structured VALUES
    ('{}', 'empty', '', 1),
    ('{1,2}', '[1,3]', 'Z', 2),
    ('[0:1]={1,2}', '(,4)', 'z', 3),
    ('{{1,2}}', '[1,)', 'a ', 4),
    ('{1,NULL}', '(,)', NULL, 5),
    ('{2147483647}', '[2147483647,)', 'ä', 6),
    ('{-2147483648}', '[-2147483648,-2147483647)', repeat('a', 63), 7);

CREATE TABLE dsl_fd_rep(k int PRIMARY KEY, elapsed interval(3), doc jsonb);
INSERT INTO dsl_fd_rep VALUES
    (1, '1 month', '{"v": 1.0}'), (2, '30 days', '{"v": 1.00}'),
    (3, '720 hours', '{"v": 1}'), (4, '-00:00:00.0014', '["ß", null]'),
    (5, 'infinity', '[]'), (6, '-infinity', 'null'), (7, NULL, NULL);

CREATE TABLE dsl_fd_containers(k int PRIMARY KEY, a numeric[], r numrange, m int8multirange);
INSERT INTO dsl_fd_containers VALUES
    (1, '[0:1]={1.0,NULL}', '[1.0,)', '{[1,3)}'),
    (2, '[0:1]={1.00,NULL}', '[1.00,)', '{[1,3)}'),
    (3, '{}', 'empty', '{}'), (4, NULL, NULL, NULL);

CREATE TYPE dsl_fd_label AS ENUM ('first', 'last');
ALTER TYPE dsl_fd_label ADD VALUE 'middle' BEFORE 'last';
CREATE TYPE dsl_fd_range AS RANGE (subtype=int4, multirange_type_name=dsl_fd_ranges);
CREATE TABLE dsl_fd_domain(k int PRIMARY KEY, b "char", addr macaddr8, words text[],
                           label dsl_fd_label, r dsl_fd_range, m dsl_fd_ranges);
INSERT INTO dsl_fd_domain VALUES
    (1, 'A', '00:11:22:33:44:55:66:77', '[0:1]={a,NULL}', 'last', '(,13)', '{(,13)}'),
    (2, 'a', 'ff:ff:ff:ff:ff:ff:ff:ff', '{A,a}', 'middle', 'empty', '{}'),
    (3, 'Z', '00:00:00:00:00:00:00:00', '{}', 'first', '[4,6]', '{[4,6]}'),
    (4, NULL, NULL, NULL, NULL, NULL, NULL);

CREATE TABLE dsl_numeric_pair_left(a numeric, b integer);
CREATE TABLE dsl_numeric_pair_right(a numeric, b integer);
INSERT INTO dsl_numeric_pair_left VALUES
    ('NaN', 1), ('NaN', 1), ('Infinity', 2), ('-Infinity', 2), (1.00, 3), (2.50, 4), (NULL, 3);
INSERT INTO dsl_numeric_pair_right VALUES
    ('NaN', 1), ('-Infinity', 2), (1.0, 3), (NULL, 3);

CREATE TABLE dsl_untrusted_checks(k int NOT NULL, j int NOT NULL);
INSERT INTO dsl_untrusted_checks VALUES (2,2);
ALTER TABLE dsl_untrusted_checks ADD CHECK (k = 1) NOT VALID;
ALTER TABLE dsl_untrusted_checks ADD CHECK (j = 1) NOT ENFORCED;

CREATE TABLE dsl_checked_keys(
    k int CHECK (k BETWEEN -1073741824 AND 1073741823),
    j int CHECK (j BETWEEN -1073741824 AND 1073741824)
);
INSERT INTO dsl_checked_keys VALUES (-1073741824,1073741824),(1,1),(1,1),(1073741823,2),(NULL,NULL);
