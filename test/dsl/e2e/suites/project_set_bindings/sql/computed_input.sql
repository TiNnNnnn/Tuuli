SELECT lo, n, is_three, flag, 42 AS marker FROM (SELECT lo, lo #~# hi AS n, lo = 3 AS is_three, lo #?# lo AS flag FROM dsl_srf_bounds) expanded ORDER BY lo,n;
