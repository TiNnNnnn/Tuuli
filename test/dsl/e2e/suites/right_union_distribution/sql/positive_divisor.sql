SELECT o.k, u.k
FROM (SELECT k FROM dsl_open_limits WHERE 4 / v <> 0 OFFSET 0) AS o
JOIN (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u ON o.k=u.k
ORDER BY 1, 2;
