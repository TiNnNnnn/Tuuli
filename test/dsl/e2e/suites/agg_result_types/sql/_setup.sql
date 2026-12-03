CREATE EXTENSION pg_orca;
CREATE TABLE agg_input(g int, v int);
INSERT INTO agg_input VALUES (1,1),(1,2),(2,2),(2,NULL),(NULL,3);
