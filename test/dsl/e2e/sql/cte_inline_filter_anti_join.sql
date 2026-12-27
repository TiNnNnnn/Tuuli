WITH c AS MATERIALIZED (
    SELECT l.k FROM dsl_eq_right AS l
    WHERE NOT EXISTS (SELECT 1 FROM dsl_insub_inner AS r WHERE r.id = l.k)
)
SELECT k FROM c WHERE k < 4 ORDER BY k;
