SELECT l.k
FROM (
    SELECT parent_id AS k
    FROM dsl_fk_child
    ORDER BY id
    LIMIT 3) AS l
WHERE EXISTS (
    SELECT 1
    FROM dsl_eq_right AS r
    WHERE l.k > 0)
ORDER BY l.k;
