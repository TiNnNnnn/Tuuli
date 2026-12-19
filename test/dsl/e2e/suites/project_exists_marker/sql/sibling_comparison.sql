SELECT o.id, EXISTS (SELECT 1 FROM dsl_notin_pairs AS i WHERE i.a = o.id) AS hit,
       o.id = 2 AS sibling
FROM dsl_insub_outer AS o
ORDER BY o.id;
