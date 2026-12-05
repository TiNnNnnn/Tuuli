CREATE EXTENSION pg_orca;
CREATE TABLE grouped_left(k integer);
CREATE TABLE grouped_right(k integer);
INSERT INTO grouped_left VALUES (1), (1), (2), (NULL);
INSERT INTO grouped_right VALUES (2), (3), (NULL), (NULL);
