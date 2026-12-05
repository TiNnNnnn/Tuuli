SELECT lo, n, flag, lo = 3 AS marker FROM
    (SELECT lo, lo #~# hi AS n, lo #?# lo AS flag FROM dsl_srf_bounds) expanded
ORDER BY lo, n;
