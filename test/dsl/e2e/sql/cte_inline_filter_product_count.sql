WITH c AS MATERIALIZED (
    SELECT a, count(b) AS n FROM dsl_bag_pair_left CROSS JOIN (VALUES (1), (1)) AS v(k) GROUP BY a
)
SELECT a, n FROM c WHERE a > 1 ORDER BY a;
