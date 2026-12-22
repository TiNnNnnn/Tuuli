SELECT lo, lo #~# bound AS n, lo #?# lo AS flag, lo = 3 AS marker, bound
FROM (SELECT lo, 2 AS bound FROM dsl_srf_bounds) src ORDER BY lo,n;
