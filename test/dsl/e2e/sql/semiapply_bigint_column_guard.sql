SELECT l.v
FROM dsl_integer_width AS l
WHERE l.v IN (SELECT (r.v % 3::bigint) * 4611686018427387904::bigint FROM dsl_integer_width AS r)
ORDER BY 1;
