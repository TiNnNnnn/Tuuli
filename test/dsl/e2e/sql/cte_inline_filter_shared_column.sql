WITH c(x,y) AS MATERIALIZED (
  SELECT id,id FROM dsl_insub_outer
  UNION ALL SELECT id,id FROM dsl_insub_inner
)
SELECT x FROM c WHERE x > 1 OR y < 0 ORDER BY x;
