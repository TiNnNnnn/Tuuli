SELECT lo, n, flag, marker, NOT dep AS dependent, n > 1 AS independent
FROM (
    SELECT lo, n, flag, marker, n < 3 AS dep FROM (
        SELECT lo, lo #~# hi AS n, lo #?# lo AS flag, 42 AS marker FROM dsl_srf_bounds
    ) expanded
) projected
ORDER BY lo, n;
