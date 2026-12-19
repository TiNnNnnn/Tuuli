SELECT o.id,
       EXISTS (SELECT 1 FROM dsl_notin_pairs i WHERE i.a = o.id) AS a_hit,
       EXISTS (SELECT 1 FROM dsl_notin_pairs j WHERE j.b = o.id) AS b_hit
FROM dsl_insub_outer o
ORDER BY o.id;
