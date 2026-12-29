SELECT u.k, o.id
FROM (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u
JOIN (SELECT k AS id FROM dsl_open_limits WHERE 4 / v <> 0 OFFSET 0) AS o ON u.k = o.id
ORDER BY 1, 2;
