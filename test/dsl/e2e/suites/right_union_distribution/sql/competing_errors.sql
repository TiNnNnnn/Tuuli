SELECT o.id,u.k
FROM (SELECT id,v FROM dsl_insub_outer ORDER BY id LIMIT 1) AS o
JOIN (
    SELECT k FROM dsl_eq_left WHERE k <= 2
    UNION ALL
    SELECT k+2147483647 FROM dsl_eq_right WHERE k >= 2
) AS u ON o.id=u.k AND 1/(o.id-u.k)>0
ORDER BY 1, 2;
