SELECT empno, deptno
FROM (
    SELECT d.empno, d.deptno
    FROM dsl_fd_numeric d JOIN dsl_agg_outer a ON a.g <= d.empno
    ORDER BY d.empno
    LIMIT 200
) AS ordered_input
GROUP BY empno, deptno
ORDER BY empno;
