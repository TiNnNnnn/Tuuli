SELECT c.id AS l, p.id AS r
FROM dsl_fk_child AS c FULL JOIN (VALUES (10), (20)) AS p(id) ON FALSE
ORDER BY l NULLS LAST, r NULLS LAST;
