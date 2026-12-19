SELECT l.k
FROM (SELECT min(parent_id) AS k FROM dsl_fk_child) AS l
WHERE EXISTS (
    SELECT 1 FROM dsl_eq_right AS r WHERE (l.k / 0) % 2 = 0);
