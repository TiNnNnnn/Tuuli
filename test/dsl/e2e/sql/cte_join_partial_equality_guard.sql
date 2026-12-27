WITH c AS MATERIALIZED (
    SELECT l.a, l.b, r.a AS x, r.b AS y
    FROM dsl_bag_pair_left AS l INNER JOIN dsl_bag_pair_right AS r ON l.a <= r.a
)
SELECT a, b, x, y FROM c WHERE a = x AND b > y ORDER BY a, b, x, y;
