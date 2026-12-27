CREATE EXTENSION pg_orca;
CREATE TABLE pairs (a int NOT NULL, b int NOT NULL);
INSERT INTO pairs VALUES (1, 2), (2, 1), (3, 4);
ANALYZE pairs;
