SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (SELECT (r.k % 3) * 1073741824 FROM dsl_eq_right AS r)
ORDER BY 1;
