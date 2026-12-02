SELECT o.id, o.v
FROM dsl_insub_outer AS o
WHERE o.id IN (SELECT i.id FROM dsl_insub_outer AS i WHERE i.v < 30)
  AND o.v > 10
ORDER BY o.id;
