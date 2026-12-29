CREATE EXTENSION IF NOT EXISTS pg_orca;
CREATE TABLE dsl_numeric_pair_left(a numeric(6,2), b int);
CREATE TABLE dsl_numeric_pair_right(a numeric(7,3), b int);
INSERT INTO dsl_numeric_pair_left VALUES (1.00,1),(1.00,1),(9999.99,2),(NULL,3),(4.00,NULL),(4.00,NULL);
INSERT INTO dsl_numeric_pair_right VALUES (1.000,1),(1.004,1),(9999.994,2),(NULL,3),(NULL,3),(4.000,NULL),(4.000,NULL);
ANALYZE;
