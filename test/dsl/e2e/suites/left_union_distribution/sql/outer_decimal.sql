SELECT u.k, scale(u.k), o.id
FROM (
    SELECT k FROM dsl_decimal_l
    UNION ALL
    SELECT k FROM dsl_decimal_r
) AS u
LEFT JOIN (SELECT id FROM dsl_insub_outer WHERE id = 1) AS o ON TRUE
ORDER BY 1, 2, 3;
