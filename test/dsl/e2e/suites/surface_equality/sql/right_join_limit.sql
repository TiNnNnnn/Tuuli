-- Original Calcite 201 shape, nonempty results and distinct error checks for each projection.
SELECT * FROM emp
RIGHT JOIN (SELECT * FROM dept LIMIT 10) AS t ON emp.deptno = t.deptno
LIMIT 10;
