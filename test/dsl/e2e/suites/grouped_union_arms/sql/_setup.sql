CREATE EXTENSION pg_orca;
CREATE TABLE gb_l(k int, v int);
CREATE TABLE gb_r(v int, k int);
INSERT INTO gb_l VALUES (1,10),(1,11),(NULL,12),(3,NULL);
INSERT INTO gb_r VALUES (0,1),(0,2),(2,NULL),(0,2);

CREATE TYPE gb_int;
CREATE FUNCTION gb_int_in(cstring) RETURNS gb_int LANGUAGE internal IMMUTABLE STRICT AS 'int4in';
CREATE FUNCTION gb_int_out(gb_int) RETURNS cstring LANGUAGE internal IMMUTABLE STRICT AS 'int4out';
CREATE TYPE gb_int (INPUT=gb_int_in, OUTPUT=gb_int_out, INTERNALLENGTH=4, PASSEDBYVALUE, ALIGNMENT=int4);
CREATE FUNCTION gb_int_eq(gb_int,gb_int) RETURNS boolean LANGUAGE internal IMMUTABLE STRICT AS 'int4eq';
CREATE OPERATOR = (LEFTARG=gb_int, RIGHTARG=gb_int, FUNCTION=gb_int_eq, HASHES);
CREATE FUNCTION gb_int_hash(gb_int) RETURNS integer LANGUAGE internal IMMUTABLE STRICT AS 'hashint4';
CREATE OPERATOR CLASS gb_int_ops DEFAULT FOR TYPE gb_int USING hash AS
    OPERATOR 1 = (gb_int,gb_int), FUNCTION 1 gb_int_hash(gb_int);
CREATE TABLE gb_alias(v gb_int);
INSERT INTO gb_alias VALUES ('-1'), ('7'), ('7'), (NULL);
CREATE TYPE signed_key;
CREATE FUNCTION key_in(cstring) RETURNS signed_key LANGUAGE internal IMMUTABLE STRICT AS 'int4in';
CREATE FUNCTION key_out(signed_key) RETURNS cstring LANGUAGE internal IMMUTABLE STRICT AS 'int4out';
CREATE TYPE signed_key (INPUT=key_in, OUTPUT=key_out, INTERNALLENGTH=4, PASSEDBYVALUE, ALIGNMENT=int4);
CREATE FUNCTION key_eq(signed_key,signed_key) RETURNS boolean LANGUAGE plpgsql IMMUTABLE STRICT AS $$
DECLARE
    x integer := $1::text::integer;
    y integer := $2::text::integer;
BEGIN
    IF (x = -2 AND y = 1) OR (x = 1 AND y = -2) THEN RAISE division_by_zero; END IF;
    RETURN x::bigint * x = y::bigint * y;
END $$;
CREATE OPERATOR = (LEFTARG=signed_key, RIGHTARG=signed_key, FUNCTION=key_eq, HASHES);
CREATE FUNCTION key_hash(signed_key) RETURNS integer LANGUAGE sql IMMUTABLE STRICT AS 'SELECT 0';
CREATE OPERATOR CLASS signed_hash_ops DEFAULT FOR TYPE signed_key USING hash AS
    OPERATOR 1 = (signed_key,signed_key), FUNCTION 1 key_hash(signed_key);
CREATE TABLE before_arm(v signed_key);
CREATE TABLE after_arm(v signed_key);
INSERT INTO before_arm VALUES ('2');
INSERT INTO after_arm VALUES ('-2'), ('1');
