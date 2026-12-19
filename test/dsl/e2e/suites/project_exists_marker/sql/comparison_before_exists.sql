SELECT o.id, o.id = 2 AS sibling, EXISTS (SELECT 1 FROM dsl_notin_pairs i WHERE i.a = o.id) AS hit FROM dsl_insub_outer o ORDER BY o.id;
