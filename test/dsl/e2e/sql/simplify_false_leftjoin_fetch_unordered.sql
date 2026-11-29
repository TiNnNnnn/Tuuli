SELECT c.id, r.id
FROM dsl_fk_child AS c
LEFT JOIN (
    SELECT p.id
    FROM dsl_fk_parent AS p
    LIMIT 1
) AS r ON FALSE
ORDER BY c.id;
