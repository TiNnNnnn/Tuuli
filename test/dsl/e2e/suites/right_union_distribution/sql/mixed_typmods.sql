SELECT o.id, u.k, scale(u.k)
FROM dsl_insub_outer o CROSS JOIN (
    SELECT k FROM dsl_decimal_l
    UNION ALL
    SELECT k FROM dsl_decimal_r
) u
WHERE o.id = 1
ORDER BY 1, 2, 3;
