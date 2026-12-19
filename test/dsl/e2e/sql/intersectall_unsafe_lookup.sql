SELECT c.parent_id FROM dsl_fk_child c JOIN dsl_fk_parent p ON c.parent_id = p.id AND p.payload / c.id > 0
INTERSECT ALL VALUES (10), (10), (20)
ORDER BY 1;
