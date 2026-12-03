SELECT lo, n, stop, m, NOT dep AS dependent, m > 1 AS independent
FROM (
    SELECT lo, n, stop, m, m < 3 AS dep FROM (
        SELECT lo, n, stop, n #~# stop AS m FROM (
            SELECT lo, n, n + 1 AS stop FROM (
                SELECT lo, lo #~# hi AS n FROM dsl_srf_bounds
            ) expanded
        ) bounded
    ) outer_set
) projected
ORDER BY lo, n, m;
