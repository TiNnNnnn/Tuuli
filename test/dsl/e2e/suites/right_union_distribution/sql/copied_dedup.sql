SELECT o.id,u.k
FROM (SELECT DISTINCT k AS id FROM dsl_eq_left) o
JOIN (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u ON o.id=u.k
ORDER BY 1, 2;
