SELECT o.id, o.id <> 2, 1+(SELECT i.b FROM (VALUES (1,6)) AS i(a,b) WHERE i.a = o.id) AS v, o.id <> 3
FROM dsl_insub_outer AS o
ORDER BY o.id;
