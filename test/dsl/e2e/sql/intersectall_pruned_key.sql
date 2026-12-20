SELECT parent_id FROM dsl_fk_child WHERE parent_id > 0
INTERSECT ALL VALUES (10), (10), (10), (20)
ORDER BY 1;
