SELECT k FROM dsl_eq_right WHERE 10 / (4 - k) > 0
INTERSECT
SELECT k FROM dsl_eq_left WHERE k > 8;
