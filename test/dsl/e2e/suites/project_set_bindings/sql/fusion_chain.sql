SELECT lo, n, flag, marker, 17 AS extra FROM (
    SELECT lo, lo #~# hi AS n, lo #?# lo AS flag, marker
    FROM (SELECT lo, hi, 42 AS marker FROM dsl_srf_bounds) src
) expanded ORDER BY lo, n;
