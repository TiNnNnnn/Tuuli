CREATE EXTENSION pg_orca;
CREATE TABLE marker_outer(g int, lhs int);
CREATE TABLE marker_inner(g int, rhs int);
INSERT INTO marker_outer VALUES (1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(7,1),(8,NULL),(9,NULL);
INSERT INTO marker_inner VALUES (2,1),(3,2),(4,NULL),(5,NULL),(5,1),(5,1),(6,2),(6,NULL),(7,2),(7,1),(8,3);
ANALYZE marker_outer;
ANALYZE marker_inner;
