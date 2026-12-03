SELECT empno, deptno, max(24/(deptno - 10))
FROM dsl_dqa
GROUP BY empno, deptno
ORDER BY empno;
