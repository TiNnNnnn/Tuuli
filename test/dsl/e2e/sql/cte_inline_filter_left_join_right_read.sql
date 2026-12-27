WITH c AS MATERIALIZED (
    SELECT l.a, r.v AS b
    FROM dsl_bag_pair_left AS l LEFT JOIN dsl_insub_outer AS r ON l.b = r.id
)
SELECT a, b FROM c WHERE b IS NULL ORDER BY a, b;
