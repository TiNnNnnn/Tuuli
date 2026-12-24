SELECT l.v
FROM dsl_integer_width AS l
WHERE l.v IN (SELECT r.k::bigint * 9223372036854775807 FROM dsl_eq_right AS r)
ORDER BY 1;
