SELECT o.k
FROM dsl_eq_left o
WHERE (SELECT o.k) < ANY (
  SELECT DISTINCT i.k FROM dsl_eq_right i)
ORDER BY 1;
