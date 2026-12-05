SELECT lo, n, n #~# n AS outer_n, 1 / (lo - lo) AS marker
FROM (SELECT lo, lo #~# hi AS n FROM dsl_empty_bounds) src ORDER BY lo, n, outer_n;
