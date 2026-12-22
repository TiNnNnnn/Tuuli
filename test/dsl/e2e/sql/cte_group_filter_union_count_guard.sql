WITH c AS MATERIALIZED (
    SELECT a, count(b) AS n
    FROM (SELECT a, b FROM dsl_bag_pair_left
          UNION ALL
          SELECT l.a, l.b FROM dsl_bag_pair_left AS l CROSS JOIN dsl_eq_right AS multiplier) AS u
    GROUP BY a
)
SELECT a, n FROM c WHERE a > 1 ORDER BY a;
