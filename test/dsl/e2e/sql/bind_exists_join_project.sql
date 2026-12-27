SELECT o.id, EXISTS (SELECT 1 FROM dsl_notin_pairs AS i WHERE i.a = o.id) AS hit
FROM dsl_insub_outer AS o JOIN dsl_insub_inner AS j ON j.id = o.id
ORDER BY o.id;
