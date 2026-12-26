WITH c AS MATERIALIZED (
    SELECT l.a, count(*) AS n
    FROM dsl_bag_pair_left l LEFT JOIN dsl_bag_pair_right r ON l.b = r.b
    GROUP BY l.a
)
SELECT a, n FROM c WHERE a > 1 ORDER BY a;
