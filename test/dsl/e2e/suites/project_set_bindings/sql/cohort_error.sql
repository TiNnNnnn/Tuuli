SELECT lo #~# hi AS n, lo #?# hi AS flag, 1 / marker AS quotient
FROM (SELECT lo, hi, lo - lo AS marker FROM dsl_empty_bounds) src;
