SELECT lo, n, flag, n #~# n AS v, hi #?# hi AS outer_flag, lo = 3 AS marker
FROM (SELECT lo, hi, lo #~# hi AS n, hi #?# hi AS flag FROM dsl_srf_bounds) src ORDER BY lo, n, v;
