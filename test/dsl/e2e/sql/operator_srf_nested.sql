SELECT lo, n, n #~# hi AS m FROM
    (SELECT lo, hi, lo #~# hi AS n FROM dsl_srf_bounds) q
ORDER BY lo, n, m;
