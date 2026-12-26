SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (SELECT r.s * 65537 FROM dsl_cast_safety AS r)
ORDER BY 1;
