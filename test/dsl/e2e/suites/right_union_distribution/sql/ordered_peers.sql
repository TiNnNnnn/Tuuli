SELECT o.id,u.k
FROM (SELECT k AS id FROM dsl_eq_left ORDER BY k OFFSET 1 LIMIT 1) AS o
JOIN (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u ON o.id=u.k
ORDER BY 1, 2;
