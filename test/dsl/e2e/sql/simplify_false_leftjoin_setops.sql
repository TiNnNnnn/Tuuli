SELECT c.id, r.id
FROM dsl_fk_child AS c
LEFT JOIN (
    (SELECT id FROM dsl_fk_parent UNION SELECT id FROM dsl_fk_child)
    INTERSECT ALL
    (SELECT id FROM dsl_fk_parent EXCEPT ALL SELECT id FROM dsl_fk_child)
    OFFSET 1
) AS r ON FALSE
ORDER BY c.id;
