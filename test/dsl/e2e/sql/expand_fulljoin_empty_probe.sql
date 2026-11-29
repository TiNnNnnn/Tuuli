SELECT l.a, l.b, r.a, r.b
FROM (SELECT a, b FROM dsl_eq_pair_left WHERE a < 0) AS l FULL OUTER JOIN dsl_eq_pair_right AS r ON r.a = l.b
ORDER BY l.a NULLS LAST, l.b NULLS LAST, r.a NULLS LAST, r.b NULLS LAST;
