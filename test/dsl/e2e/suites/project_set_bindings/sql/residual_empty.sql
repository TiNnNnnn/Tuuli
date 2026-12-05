SELECT 1 / (n - 1) AS quotient, 42 AS marker
FROM (SELECT lo #~# hi AS n FROM dsl_empty_bounds) src;
