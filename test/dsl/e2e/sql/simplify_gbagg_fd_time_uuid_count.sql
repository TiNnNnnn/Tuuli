SELECT d.empno, d.clock_key, d.uuid_key, count(*)
FROM dsl_fd_value d JOIN dsl_agg_outer a ON a.g <= d.empno
GROUP BY d.empno, d.clock_key, d.uuid_key ORDER BY d.empno;
