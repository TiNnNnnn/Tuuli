CREATE EXTENSION IF NOT EXISTS pg_orca;
CREATE TABLE version_input(i integer, j integer);
INSERT INTO version_input VALUES (1, 2), (1, 2), (1, 3), (2, 2), (NULL, 2);
ANALYZE version_input;
