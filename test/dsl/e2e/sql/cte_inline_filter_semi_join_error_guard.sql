WITH c AS MATERIALIZED (
    SELECT l.k FROM dsl_eq_left AS l
    WHERE EXISTS (SELECT r.k FROM dsl_eq_right AS r WHERE r.k = l.k)
)
SELECT k FROM c WHERE 6 / (3 - k) = 3 ORDER BY k;
