SELECT u.k, u.v, o.b
FROM (
    SELECT a AS k, b AS v FROM dsl_eq_pair_left WHERE a = 1
    UNION ALL
    SELECT a, a FROM dsl_eq_pair_right WHERE a = 2
    UNION ALL
    SELECT b, a FROM dsl_eq_pair_right WHERE a IS NULL OR b IS NULL
) AS u LEFT JOIN (SELECT a, b FROM dsl_eq_pair_right WHERE 1 / (a - 1) > 0) AS o
ON u.k = o.a
ORDER BY 1, 2, 3;
