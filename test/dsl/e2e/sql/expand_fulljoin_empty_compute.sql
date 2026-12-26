SELECT count(r.a), count(*)
FROM dsl_eq_pair_left AS l FULL JOIN dsl_eq_pair_right AS r ON FALSE;
