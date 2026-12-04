SELECT q.g FROM (
    SELECT a.g, (SELECT d.day_key FROM dsl_fd_numeric AS d WHERE d.empno >= a.g) AS day_key
    FROM dsl_agg_outer AS a GROUP BY 1, 2
) AS q GROUP BY q.g ORDER BY q.g;
