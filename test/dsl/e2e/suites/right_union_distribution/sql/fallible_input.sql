SELECT o.id,u.k
FROM (SELECT id,v FROM dsl_insub_outer WHERE 1/(id-1)>0 OFFSET 0) AS o
JOIN (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k FROM dsl_eq_right WHERE k >= 2
) AS u ON o.id = u.k
ORDER BY 1, 2;
