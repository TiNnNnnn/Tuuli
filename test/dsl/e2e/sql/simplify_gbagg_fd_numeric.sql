SELECT d.empno, d.deptno FROM dsl_fd_numeric d
JOIN dsl_agg_outer a ON a.g <= d.empno
GROUP BY d.empno, d.deptno ORDER BY d.empno;
