SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (SELECT 2 / (CASE WHEN r.s IS NULL THEN 0 ELSE 1 END) FROM dsl_cast_safety AS r)
ORDER BY 1;
