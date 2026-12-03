SELECT lo, lo #~# hi AS n, lo #?# (hi+1) AS flag
FROM dsl_srf_bounds ORDER BY lo, n NULLS LAST, flag;
