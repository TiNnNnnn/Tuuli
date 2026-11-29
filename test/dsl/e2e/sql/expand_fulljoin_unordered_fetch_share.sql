SELECT count(*), count(r.id)
FROM dsl_fk_parent AS p
FULL JOIN (SELECT id FROM dsl_fk_parent LIMIT 1) AS r ON p.id = r.id;
