CREATE EXTENSION pg_orca;
CREATE TABLE dedup_left(id int PRIMARY KEY);
CREATE TABLE dedup_right(id int PRIMARY KEY);
INSERT INTO dedup_left VALUES (1), (2), (3);
INSERT INTO dedup_right VALUES (1), (3), (4);
ANALYZE dedup_left;
ANALYZE dedup_right;
