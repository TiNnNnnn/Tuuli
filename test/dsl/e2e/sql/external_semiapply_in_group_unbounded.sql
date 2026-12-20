SELECT p.a, p.b, (
    SELECT count(*) FROM dsl_window_partitions AS b
    WHERE b.id IN (
        SELECT c.a FROM dsl_bag_pair_left AS c CROSS JOIN dsl_eq_right AS multiplier
        WHERE c.a = b.k AND c.b > p.b
        GROUP BY c.a, c.b
        HAVING count(*) >= 1)) AS matches
FROM dsl_bag_pair_left AS p
ORDER BY p.a, p.b;
