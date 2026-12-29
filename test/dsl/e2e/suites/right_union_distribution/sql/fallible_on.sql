SELECT o.id,u.k
FROM dsl_insub_outer o
JOIN (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u ON 1/(o.id-u.k)>0
ORDER BY 1, 2;
