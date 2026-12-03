CREATE EXTENSION IF NOT EXISTS pg_orca;
CREATE TABLE key_parent(k int PRIMARY KEY, extra int NOT NULL);
CREATE TABLE key_child(k int NOT NULL REFERENCES key_parent(k), extra int NOT NULL);
INSERT INTO key_parent VALUES (1,10),(2,20),(3,30);
INSERT INTO key_child VALUES (1,10),(2,99),(3,30);
ANALYZE key_parent;
ANALYZE key_child;

CREATE TABLE key_pair_parent(a int, b int, PRIMARY KEY (a,b));
CREATE TABLE key_pair_child(a int NOT NULL, b int NOT NULL,
                            FOREIGN KEY (a,b) REFERENCES key_pair_parent);
INSERT INTO key_pair_parent VALUES (1,2),(2,1),(3,5);
INSERT INTO key_pair_child VALUES (1,2),(1,2),(2,1),(3,5);
ANALYZE key_pair_parent;
ANALYZE key_pair_child;

CREATE TABLE deferred_child(a int NOT NULL, b int NOT NULL,
    FOREIGN KEY (a,b) REFERENCES key_pair_parent DEFERRABLE INITIALLY DEFERRED);
INSERT INTO deferred_child VALUES (1,2);

CREATE FUNCTION read_pending_fk() RETURNS TABLE(a int, b int) LANGUAGE plpgsql AS $$
BEGIN
    INSERT INTO deferred_child VALUES (71,72);
    RETURN QUERY SELECT DISTINCT c.a, c.b FROM deferred_child c
                 JOIN key_pair_parent p ON c.a = p.a AND c.b = p.b;
    DELETE FROM deferred_child c WHERE c.a = 71;
END
$$;
