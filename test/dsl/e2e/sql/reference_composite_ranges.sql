SELECT l.k1, l.k2, r.k1
FROM dsl_composite_fk_parent AS l
LEFT JOIN (
    SELECT k1, k2 FROM dsl_composite_fk_parent
    WHERE k1 > 0 AND k2 <= 300
) AS r ON r.k1 = l.k1 AND r.k2 = l.k2
WHERE l.k1 >= 10 AND l.k2 <= 200
ORDER BY l.k1, l.k2;
