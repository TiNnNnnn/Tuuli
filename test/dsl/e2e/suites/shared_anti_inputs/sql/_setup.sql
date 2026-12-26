CREATE EXTENSION IF NOT EXISTS pg_orca;
CREATE TABLE dsl_eq_right(k int NOT NULL);
INSERT INTO dsl_eq_right VALUES (1),(2),(2),(4);
CREATE TABLE dsl_eq_pair_left(a int, b int);
INSERT INTO dsl_eq_pair_left VALUES
    (1,1),(1,1),(1,2),(2,2),(2,NULL),(NULL,3);
ANALYZE dsl_eq_pair_left;
ANALYZE dsl_eq_right;
