SELECT l.v
FROM dsl_integer_width AS l
WHERE l.v IN (SELECT (r.k::bigint * 4294967296) / (-1) FROM dsl_eq_right AS r)
ORDER BY 1;
