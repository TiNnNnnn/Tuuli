SELECT l.empno, l.deptno, r.g, r.v, count(*)
FROM dsl_dqa l JOIN dsl_agg_outer r ON l.empno <= r.g
GROUP BY l.empno, l.deptno, r.g, r.v
ORDER BY 1, 3, 4;
