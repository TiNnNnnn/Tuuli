WITH c(lk, rk) AS MATERIALIZED (
    SELECT l.k, r.k
    FROM dsl_eq_left AS l FULL JOIN dsl_eq_right AS r ON l.k = r.k
)
-- An unfiltered reader prevents the producer from inheriting the first reader's filter.
SELECT 0 AS reader, lk, rk FROM c WHERE lk >= 2
UNION ALL
SELECT 1, lk, rk FROM c
ORDER BY reader, lk, rk;
