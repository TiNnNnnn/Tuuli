SELECT lo, marker = 17 AS equals17, lo #~# hi AS n, marker IS NULL AS missing, lo #?# lo AS flag
FROM (SELECT lo, hi, 42 AS marker FROM dsl_srf_bounds) src ORDER BY lo, n;
