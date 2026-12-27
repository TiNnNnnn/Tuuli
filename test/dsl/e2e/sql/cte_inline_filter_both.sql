WITH c AS MATERIALIZED (
    SELECT l.a, l.b, r.id, r.v
    FROM dsl_bag_pair_left AS l INNER JOIN dsl_insub_outer AS r ON l.b < r.id
)
SELECT a, b, id, v FROM c WHERE a > 1 AND v > 25 ORDER BY a, b;
