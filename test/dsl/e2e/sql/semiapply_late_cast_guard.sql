SELECT l.v
FROM dsl_integer_width AS l
WHERE l.v IN (SELECT (r.k * 1073741824)::bigint FROM dsl_eq_right AS r)
ORDER BY 1;
