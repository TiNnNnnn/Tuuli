WITH c AS MATERIALIZED (
    SELECT a, count(DISTINCT b) AS n FROM dsl_bag_pair_left GROUP BY a
)
SELECT a, n FROM c WHERE a > 0 ORDER BY a;
