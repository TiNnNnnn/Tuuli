SELECT lo #~# hi AS n, 1 / marker AS quotient, lo #?# hi AS flag
FROM (SELECT lo, hi, lo - lo AS marker FROM dsl_empty_bounds) src;
