SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (SELECT r.k * 2147483647 FROM dsl_untrusted_checks AS r)
ORDER BY 1;
