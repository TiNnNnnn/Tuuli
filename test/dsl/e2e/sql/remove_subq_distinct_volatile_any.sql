SELECT o.id
FROM dsl_insub_outer AS o
WHERE o.id = 1 AND o.id #?= ANY (
    SELECT DISTINCT i.b FROM dsl_notin_reprobe AS i WHERE i.a = o.id)
ORDER BY o.id;
