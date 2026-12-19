CREATE EXTENSION pg_orca;
CREATE TABLE dedup_left(id int PRIMARY KEY);
CREATE TABLE dedup_right(id int PRIMARY KEY);
INSERT INTO dedup_left VALUES (1), (2), (3);
INSERT INTO dedup_right VALUES (1), (3), (4);
ANALYZE dedup_left;
ANALYZE dedup_right;

-- A known input key makes DISTINCT redundant for rows, but hashing v can fail.
CREATE TYPE dedup_value;
CREATE FUNCTION dedup_in(cstring) RETURNS dedup_value LANGUAGE internal IMMUTABLE STRICT AS 'int4in';
CREATE FUNCTION dedup_out(dedup_value) RETURNS cstring LANGUAGE internal IMMUTABLE STRICT AS 'int4out';
CREATE TYPE dedup_value (INPUT=dedup_in, OUTPUT=dedup_out, INTERNALLENGTH=4, PASSEDBYVALUE, ALIGNMENT=int4);
CREATE FUNCTION dedup_eq(dedup_value, dedup_value) RETURNS bool LANGUAGE internal IMMUTABLE STRICT AS 'int4eq';
CREATE OPERATOR = (LEFTARG=dedup_value, RIGHTARG=dedup_value, FUNCTION=dedup_eq, HASHES);
CREATE FUNCTION dedup_hash(dedup_value) RETURNS int LANGUAGE plpgsql IMMUTABLE STRICT AS $$
BEGIN
    IF $1::text = '13' THEN RAISE division_by_zero; END IF;
    RETURN hashint4($1::text::int);
END $$;
CREATE OPERATOR CLASS dedup_hash_ops DEFAULT FOR TYPE dedup_value USING hash AS
    OPERATOR 1 = (dedup_value,dedup_value), FUNCTION 1 dedup_hash(dedup_value);
CREATE TABLE dedup_values(k int PRIMARY KEY, v dedup_value);
INSERT INTO dedup_values VALUES (1,'13'),(2,'13'),(3,'13');
ANALYZE dedup_values;

CREATE TABLE dedup_arrays(k int PRIMARY KEY, v dedup_value[]);
INSERT INTO dedup_arrays SELECT k, ARRAY[v] FROM dedup_values;
ANALYZE dedup_arrays;

CREATE FUNCTION dedup_checked_cmp(int, int) RETURNS int LANGUAGE plpgsql IMMUTABLE STRICT AS $$
BEGIN
    IF $1 = 13 OR $2 = 13 THEN RAISE division_by_zero; END IF;
    RETURN btint4cmp($1, $2);
END $$;
CREATE OPERATOR CLASS dedup_checked_ops FOR TYPE int USING btree AS
    OPERATOR 1 <, OPERATOR 2 <=, OPERATOR 3 =, OPERATOR 4 >=, OPERATOR 5 >,
    FUNCTION 1 dedup_checked_cmp(int, int);
CREATE TYPE dedup_range AS RANGE (subtype=int, subtype_opclass=dedup_checked_ops);
CREATE TABLE dedup_ranges(k int PRIMARY KEY, v dedup_range);
INSERT INTO dedup_ranges VALUES (1, '(,13)'), (2, '(,13)');

CREATE TYPE dedup_enum AS ENUM ('safe', 'guarded');
CREATE FUNCTION dedup_enum_cmp(dedup_enum,dedup_enum) RETURNS int LANGUAGE plpgsql IMMUTABLE STRICT AS $$
BEGIN
    IF $1::text = 'guarded' OR $2::text = 'guarded' THEN RAISE division_by_zero; END IF;
    RETURN enum_cmp($1, $2);
END $$;
CREATE FUNCTION dedup_enum_lt(dedup_enum,dedup_enum) RETURNS bool LANGUAGE sql IMMUTABLE STRICT
    AS 'SELECT dedup_enum_cmp($1,$2) < 0';
CREATE FUNCTION dedup_enum_eq(dedup_enum,dedup_enum) RETURNS bool LANGUAGE internal IMMUTABLE STRICT AS 'enum_eq';
CREATE OPERATOR < (LEFTARG=dedup_enum, RIGHTARG=dedup_enum, FUNCTION=dedup_enum_lt);
CREATE OPERATOR = (LEFTARG=dedup_enum, RIGHTARG=dedup_enum, FUNCTION=dedup_enum_eq);
CREATE OPERATOR CLASS dedup_enum_ops DEFAULT FOR TYPE dedup_enum USING btree AS
    OPERATOR 1 < (dedup_enum,dedup_enum), OPERATOR 3 = (dedup_enum,dedup_enum),
    FUNCTION 1 dedup_enum_cmp(dedup_enum,dedup_enum);
CREATE TABLE dedup_enums(k int PRIMARY KEY, v dedup_enum);
INSERT INTO dedup_enums VALUES (1,'guarded'),(2,'safe');

CREATE TYPE dedup_stage AS ENUM ('keep', 'match');
CREATE TYPE dedup_span AS RANGE (subtype=int4);
CREATE TABLE dedup_keys_left(k dedup_stage, v dedup_span);
CREATE TABLE dedup_keys_right(k dedup_stage, v dedup_span);
INSERT INTO dedup_keys_left VALUES ('keep','[2,4)'), ('match','[1,3)'), (NULL,NULL), ('keep','[2,4)');
INSERT INTO dedup_keys_right VALUES ('match','[1,3)'), (NULL,NULL);

-- The first plan may remove DISTINCT using the total hash. Replacing the
-- support function must make the same prepared query observe division by zero.
CREATE FUNCTION prepared_dedup_error() RETURNS text LANGUAGE plpgsql VOLATILE
SET plan_cache_mode = force_generic_plan AS $body$
DECLARE
    original text := pg_get_functiondef('dedup_hash(dedup_value)'::regprocedure);
    observed text := 'missing error';
BEGIN
    EXECUTE $sql$CREATE OR REPLACE FUNCTION dedup_hash(dedup_value) RETURNS int
        LANGUAGE internal IMMUTABLE STRICT AS 'hashint4'$sql$;
    PREPARE checked_dedup AS SELECT DISTINCT v, k FROM dedup_values ORDER BY k;
    EXECUTE 'EXECUTE checked_dedup';
    EXECUTE original;
    BEGIN
        EXECUTE 'EXECUTE checked_dedup';
    EXCEPTION WHEN division_by_zero THEN
        observed := SQLSTATE;
    END;
    DEALLOCATE checked_dedup;
    RETURN observed;
END $body$;
