SELECT o.id, EXISTS (SELECT 1 FROM dsl_notin_pairs AS i WHERE i.a = o.id) AS hit,
       dsl_statement_flag(o.id,0) AS flip
FROM dsl_insub_outer o ORDER BY o.id;
