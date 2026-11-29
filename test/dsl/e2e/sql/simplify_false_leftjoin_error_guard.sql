SELECT c.id, r.v
FROM dsl_fk_child AS c
LEFT JOIN (
    SELECT 1 / (p.id - p.id) AS v
    FROM dsl_fk_parent AS p
    LIMIT 1
) AS r ON FALSE
ORDER BY c.id;
