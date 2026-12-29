SELECT u.k, o.id
FROM (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u
LEFT JOIN (SELECT k AS id FROM dsl_eq_left ORDER BY k OFFSET 1 LIMIT 1) AS o ON u.k = o.id
ORDER BY 1, 2;
