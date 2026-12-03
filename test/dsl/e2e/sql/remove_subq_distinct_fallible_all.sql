SELECT o.id
FROM dsl_insub_outer AS o
WHERE 10 / (o.id - 1) <> ALL (
    SELECT DISTINCT i.b FROM dsl_notin_reprobe AS i WHERE i.a = o.id)
ORDER BY o.id;
