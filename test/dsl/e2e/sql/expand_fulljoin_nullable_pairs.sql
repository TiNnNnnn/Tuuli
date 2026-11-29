SELECT l.a, l.b, r.a, r.b
FROM dsl_eq_pair_left AS l FULL OUTER JOIN dsl_eq_pair_right AS r ON l.a = r.a
ORDER BY l.a NULLS LAST, l.b NULLS LAST, r.a NULLS LAST, r.b NULLS LAST;
