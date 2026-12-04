SELECT d.empno, d.day_key FROM dsl_fd_numeric d
JOIN dsl_agg_outer a ON a.g <= d.empno
GROUP BY d.empno, d.day_key ORDER BY d.empno;
