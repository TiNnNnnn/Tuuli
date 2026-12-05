SELECT lo, hi #~# hi AS n, lo = 3 AS is_three, hi #?# hi AS flag, marker
FROM (SELECT lo, hi, hi = 2 AS marker FROM dsl_srf_bounds) src ORDER BY lo, n;
