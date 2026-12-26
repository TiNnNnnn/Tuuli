SELECT l.id
FROM dsl_cast_safety AS l
WHERE l.s IN (SELECT -32768 / coalesce(r.s + 32769, 2) FROM dsl_cast_safety AS r)
ORDER BY 1;
