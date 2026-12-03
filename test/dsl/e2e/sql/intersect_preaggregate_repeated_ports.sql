SELECT a, b, b FROM dsl_eq_pair_left
INTERSECT
SELECT a, a, b FROM dsl_eq_pair_left
ORDER BY 1 NULLS LAST;
