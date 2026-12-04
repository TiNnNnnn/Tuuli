SELECT l.empno, l.deptno, r.id, r.v, count(*)
FROM dsl_dqa l JOIN dsl_insub_outer r ON l.empno <= r.id
GROUP BY l.empno, l.deptno, r.id, r.v
ORDER BY 1, 3, 4;
