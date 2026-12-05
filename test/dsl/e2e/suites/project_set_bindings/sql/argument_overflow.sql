SELECT lo, n, n #~# (n + 1) AS outer_n, lo = 3 AS marker, n = 2 AS from_lower
FROM (SELECT lo, lo #~# hi AS n FROM dsl_extreme_bounds) src ORDER BY lo, n, outer_n;
