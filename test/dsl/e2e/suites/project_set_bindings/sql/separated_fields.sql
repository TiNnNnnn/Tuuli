SELECT lo, n, n #~# n AS outer_n, lo = 3 AS marker, n = 2 AS from_lower, lo = 4 AS second_marker
FROM (SELECT lo, lo #~# hi AS n FROM dsl_srf_bounds) src ORDER BY lo, n, outer_n;
