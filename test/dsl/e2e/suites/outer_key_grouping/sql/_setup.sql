CREATE EXTENSION pg_orca;
CREATE TABLE keyed_l(id int PRIMARY KEY, v int);
INSERT INTO keyed_l VALUES (1,10),(2,20),(3,NULL),(4,40),(5,10),(6,NULL);
CREATE TABLE heap_l(id int, v int);
INSERT INTO heap_l SELECT * FROM keyed_l;
INSERT INTO heap_l VALUES (1,10),(5,10);
CREATE TABLE right_rows(k int,v int);
INSERT INTO right_rows VALUES (1,10),(1,10),(1,9),(2,NULL),(3,NULL),(5,10),(NULL,30);
CREATE TABLE nullable_key_l(owner_key int UNIQUE, id int, v int);
INSERT INTO nullable_key_l SELECT NULL, id, v FROM heap_l;

CREATE TABLE pairs_l(k int, slot int, v int, PRIMARY KEY(k,slot));
INSERT INTO pairs_l VALUES (1,1,10),(1,2,10),(2,1,10),(2,2,NULL),(4,1,10);
