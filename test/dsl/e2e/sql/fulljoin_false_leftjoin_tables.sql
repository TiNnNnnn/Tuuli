SELECT c.id AS l, p.id AS r
FROM dsl_fk_child AS c FULL JOIN dsl_fk_parent AS p ON FALSE
ORDER BY l NULLS LAST, r NULLS LAST;
