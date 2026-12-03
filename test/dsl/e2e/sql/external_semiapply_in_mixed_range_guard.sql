SELECT p.a, p.b, (
    SELECT count(*) FROM dsl_residual_outer AS b
    WHERE b.id IN (
        SELECT c.k FROM dsl_window_partitions AS c
        WHERE c.k = b.status AND c.seq > p.b)) AS matches
FROM dsl_bag_pair_left AS p
ORDER BY p.a, p.b;
