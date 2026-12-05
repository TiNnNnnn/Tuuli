SELECT lo, lo #~# hi AS n, lo #?# lo AS flag, marker IS NULL AS missing, marker = 17 AS equals17
FROM (SELECT lo, hi, 42 AS marker FROM dsl_srf_bounds) src ORDER BY lo, n;
