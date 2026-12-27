WITH c AS MATERIALIZED (
    SELECT l.a, l.b, r.a AS id, r.b AS v
    FROM dsl_bag_pair_left AS l INNER JOIN dsl_bag_pair_right AS r ON l.a < r.a
)
SELECT a, b, id, v FROM c WHERE b = id AND v > 1 ORDER BY a, b, id, v NULLS LAST;
