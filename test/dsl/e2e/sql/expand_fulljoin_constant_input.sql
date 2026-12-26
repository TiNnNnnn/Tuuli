SELECT count(*)
FROM dsl_eq_pair_left AS l FULL JOIN (SELECT NULL::int AS a) AS r ON l.b = r.a;
