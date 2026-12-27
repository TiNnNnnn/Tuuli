WITH c AS MATERIALIZED (
    SELECT l.k FROM dsl_eq_right AS l
    WHERE NOT EXISTS (SELECT 1 FROM dsl_insub_inner AS r WHERE r.id = l.k)
)
SELECT k FROM c WHERE 6 / (k - 1) = 6 ORDER BY k;
