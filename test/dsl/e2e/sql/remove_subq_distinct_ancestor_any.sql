SELECT o.k
FROM dsl_eq_left o
WHERE EXISTS (
  SELECT 1 FROM dsl_eq_right z
  WHERE o.k < ANY (
    SELECT DISTINCT i.k FROM dsl_eq_right i WHERE i.k >= z.k
  )
)
ORDER BY 1;
