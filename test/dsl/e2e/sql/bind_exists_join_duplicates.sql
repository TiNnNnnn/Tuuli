SELECT o.id, EXISTS (SELECT 1 FROM dsl_notin_pairs AS i WHERE i.a = o.id) AS hit
FROM dsl_insub_outer AS o JOIN dsl_eq_left AS j ON j.k = o.id
ORDER BY o.id;
