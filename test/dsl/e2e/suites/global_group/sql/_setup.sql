CREATE EXTENSION pg_orca;
CREATE TABLE gb_l(k int, v int);
CREATE TABLE gb_r(v int, k int);
INSERT INTO gb_l VALUES (1,10),(1,11),(NULL,12),(3,NULL);
INSERT INTO gb_r VALUES (0,1),(0,2),(2,NULL),(0,2);
