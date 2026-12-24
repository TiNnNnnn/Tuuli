SELECT l.v
FROM dsl_integer_width AS l
WHERE l.v IN (SELECT r.k::bigint * 1073741824 FROM dsl_eq_right AS r)
ORDER BY 1;
