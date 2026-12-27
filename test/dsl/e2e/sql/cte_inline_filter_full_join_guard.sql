WITH c(lk, rk) AS MATERIALIZED (
    SELECT l.k, r.k
    FROM dsl_eq_left AS l FULL JOIN dsl_eq_right AS r ON l.k = r.k
)
SELECT lk, rk FROM c WHERE lk IS NULL ORDER BY lk, rk NULLS LAST;
