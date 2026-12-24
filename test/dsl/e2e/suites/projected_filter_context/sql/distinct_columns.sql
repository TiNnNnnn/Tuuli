WITH c(x,y) AS MATERIALIZED (
  SELECT id,v FROM dsl_insub_outer
  UNION ALL SELECT v,id FROM dsl_insub_outer
)
SELECT x,y FROM c WHERE x > 20 OR y = 10 ORDER BY x,y;
