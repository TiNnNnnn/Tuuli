WITH c AS MATERIALIZED (
    SELECT l.a, count(*) AS n
    FROM dsl_bag_pair_left l LEFT JOIN (VALUES (2), (2)) AS v(k) ON l.b = v.k
    GROUP BY l.a
)
SELECT a, n FROM c WHERE a > 1 ORDER BY a;
