SELECT p.a, p.b
FROM dsl_bag_pair_left AS p
WHERE EXISTS (
    SELECT 1
    FROM dsl_residual_outer AS b
    WHERE b.id IN (
        SELECT c.id
        FROM dsl_window_partitions AS c
        WHERE p.a = c.k AND c.seq = p.b))
ORDER BY p.a, p.b;
