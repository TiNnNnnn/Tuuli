SELECT a, b FROM dsl_eq_pair_left
UNION ALL
SELECT a, b FROM dsl_eq_pair_right WHERE 1 / (a - 1) = 0;
