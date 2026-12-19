SELECT o.id, (SELECT max(i.deptno + o.v) FROM dsl_dqa i
              GROUP BY i.empno, i.deptno ORDER BY i.empno LIMIT 1)
FROM dsl_insub_outer o ORDER BY o.id;
