SELECT lo, n, m, NOT dep AS dependent, m > 1 AS independent
FROM (
    SELECT lo, n, m, m < 3 AS dep FROM (
        SELECT lo, n, n #~# hi AS m FROM (
            SELECT lo, hi, lo #~# hi AS n FROM dsl_srf_bounds
        ) inner_set
    ) outer_set
) projected
ORDER BY lo, n, m;
