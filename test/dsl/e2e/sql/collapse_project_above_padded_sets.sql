SELECT lo, n, flag, NOT dep AS dependent, n > 1 AS independent
FROM (
    SELECT lo, n, flag, n < 3 AS dep FROM (
        SELECT lo, lo #~# hi AS n, lo #?# lo AS flag FROM dsl_srf_bounds
    ) expanded
) projected
ORDER BY lo, n;
