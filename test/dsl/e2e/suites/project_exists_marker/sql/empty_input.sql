SELECT o.id, EXISTS (SELECT 1 FROM dsl_notin_pairs AS i WHERE i.a = o.id) AS hit
FROM dsl_insub_outer AS o
WHERE o.id > 10
ORDER BY o.id;
