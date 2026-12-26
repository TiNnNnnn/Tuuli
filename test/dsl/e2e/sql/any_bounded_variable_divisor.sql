SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (SELECT 4 / (r.k % 3 + 3) FROM dsl_eq_right AS r)
ORDER BY 1;
