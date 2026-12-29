SELECT u.k, o.id
FROM (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u
LEFT JOIN (SELECT DISTINCT k AS id FROM dsl_eq_left WHERE k < 0) AS o ON u.k = o.id
ORDER BY 1, 2;
