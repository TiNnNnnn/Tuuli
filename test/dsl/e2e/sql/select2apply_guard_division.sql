SELECT o.id
FROM dsl_insub_outer AS o
WHERE o.id <> 1
  AND (SELECT 10 / (o.id - 1)) > 0
ORDER BY o.id;
