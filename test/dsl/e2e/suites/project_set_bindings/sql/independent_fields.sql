SELECT lo, lo #~# hi AS n, lo = 3 AS is_three, lo #?# lo AS flag, marker
FROM (SELECT lo, hi, 42 AS marker FROM dsl_srf_bounds) src ORDER BY lo, n;
