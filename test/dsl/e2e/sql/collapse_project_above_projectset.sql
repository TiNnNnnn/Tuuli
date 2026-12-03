SELECT lo, n, NOT dep AS dependent, n > 1 AS independent
FROM (
    SELECT lo, n, n < 3 AS dep
    FROM (SELECT lo, lo #~# hi AS n FROM dsl_srf_bounds) expanded
) projected
ORDER BY lo, n;
