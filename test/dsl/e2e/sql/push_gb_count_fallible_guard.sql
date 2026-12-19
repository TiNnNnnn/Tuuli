SELECT c.parent_id, count(3 / (c.id - 2))
FROM dsl_fk_nullable_child c JOIN dsl_fk_parent p ON p.id = c.parent_id
GROUP BY c.parent_id
ORDER BY c.parent_id;
