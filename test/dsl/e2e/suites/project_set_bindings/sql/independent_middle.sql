SELECT lo, n, n #~# n AS outer_n, n = 1 AS first_flag, lo = 3 AS marker, n = 2 AS from_lower
FROM (SELECT lo, lo #~# hi AS n FROM dsl_srf_bounds) src ORDER BY lo, n, outer_n;
