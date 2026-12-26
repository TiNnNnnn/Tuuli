SELECT l.id
FROM (VALUES (1, (-32768)::smallint), (2, 32767::smallint), (3, NULL::smallint)) AS l(id, s)
WHERE l.s < ANY (SELECT k FROM dsl_eq_right)
ORDER BY 1;
