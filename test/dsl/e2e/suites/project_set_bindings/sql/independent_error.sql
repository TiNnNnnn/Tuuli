SELECT lo #~# hi AS n, 1 / (lo - lo) AS quotient, lo #?# hi AS flag, marker
FROM (SELECT lo, hi, 42 AS marker FROM dsl_empty_bounds) src;
