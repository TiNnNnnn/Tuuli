SELECT o.a, o.b
FROM dsl_bag_pair_left AS o
WHERE o.b IN (
    SELECT max(i.id)
    FROM dsl_window_partitions AS i
    WHERE i.k = o.a
    GROUP BY i.seq
    HAVING max(i.id) <= 4)
ORDER BY o.a, o.b;
