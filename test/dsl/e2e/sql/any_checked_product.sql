SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (SELECT r.k * 2 FROM dsl_checked_keys AS r)
ORDER BY 1;
