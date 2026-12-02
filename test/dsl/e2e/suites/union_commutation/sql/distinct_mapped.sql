SELECT a, b FROM dsl_eq_pair_left
UNION
SELECT b, a FROM dsl_eq_pair_right
ORDER BY 1, 2;
