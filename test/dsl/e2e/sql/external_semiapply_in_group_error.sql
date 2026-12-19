SELECT p.a, p.b, (
    SELECT count(*) FROM dsl_window_partitions AS b
    WHERE b.id IN (
        SELECT c.k FROM dsl_window_partitions AS c
        WHERE c.k = b.k AND c.id > p.b
        GROUP BY c.k, c.payload
        HAVING min(144 / (c.id - 8)) < 0)) AS matches
FROM dsl_bag_pair_left AS p
ORDER BY p.a, p.b;
