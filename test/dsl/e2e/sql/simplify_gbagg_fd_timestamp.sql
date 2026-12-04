SELECT d.empno, d.stamp_key FROM dsl_fd_ts d
JOIN dsl_agg_outer a ON a.g <= d.empno
GROUP BY d.empno, d.stamp_key ORDER BY d.empno;
