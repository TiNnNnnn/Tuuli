SELECT o.id, o.ctid, EXISTS (SELECT 1 FROM dsl_notin_pairs AS i WHERE i.a = o.id) AS hit
FROM dsl_insub_outer AS o
ORDER BY o.id;
