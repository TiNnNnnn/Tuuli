SELECT c.id, r.id
FROM dsl_fk_child AS c
LEFT JOIN (
    SELECT p.id
    FROM dsl_fk_parent AS p
    ORDER BY p.id USING <^ OFFSET 1
) AS r ON FALSE
ORDER BY c.id;
