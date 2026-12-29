SELECT l.k
FROM dsl_eq_left AS l
WHERE EXISTS (
    SELECT 1 FROM dsl_window_partitions AS r
    WHERE l.k = r.k AND r.id = r.seq
)
ORDER BY l.k;
