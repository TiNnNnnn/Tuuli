SELECT empno, deptno, sum(deptno)
FROM dsl_dqa
GROUP BY empno, deptno
ORDER BY empno;
