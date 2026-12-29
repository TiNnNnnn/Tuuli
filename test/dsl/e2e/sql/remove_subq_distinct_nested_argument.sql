SELECT o.k
FROM dsl_eq_left o
WHERE EXISTS (SELECT 1 FROM dsl_eq_right x WHERE o.k = x.k)
  = ANY (SELECT DISTINCT i.k > 1 FROM dsl_eq_right i)
ORDER BY 1;
