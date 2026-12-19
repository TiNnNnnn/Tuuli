SELECT p.a, p.b, (
    SELECT count(*) FROM dsl_window_partitions AS b
    WHERE b.id IN (
        SELECT c.k FROM dsl_window_partitions AS c
        JOIN dsl_insub_outer AS d ON d.id = c.id
        WHERE c.k = b.k AND c.seq > p.b)) AS matches
FROM dsl_bag_pair_left AS p
ORDER BY p.a, p.b;
