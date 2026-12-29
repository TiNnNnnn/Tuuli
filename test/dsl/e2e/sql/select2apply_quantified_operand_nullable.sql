SELECT o.k
FROM dsl_eq_left o
WHERE (SELECT NULLIF(o.k, 2))::bigint + 1 < ALL (
  SELECT DISTINCT i.k FROM dsl_eq_right i WHERE i.k > 2)
ORDER BY 1;
