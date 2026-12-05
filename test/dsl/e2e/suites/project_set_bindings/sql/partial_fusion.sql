SELECT lo, n IS NULL AS was_null, 42 AS marker, n > 1 AS large
FROM (SELECT lo, lo #~# hi AS n FROM dsl_srf_bounds) src ORDER BY lo,n;
