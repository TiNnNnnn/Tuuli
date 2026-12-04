SELECT d.empno, d.time_key FROM dsl_fd_time d
JOIN dsl_agg_outer a ON a.g = d.empno
GROUP BY d.empno, d.time_key ORDER BY d.empno;
