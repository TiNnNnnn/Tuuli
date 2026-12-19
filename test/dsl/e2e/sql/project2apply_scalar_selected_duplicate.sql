SELECT o.id, (SELECT i.b FROM (VALUES (1,6),(1,6)) AS i(a,b) WHERE i.a = o.id) AS v
FROM dsl_insub_outer AS o
ORDER BY o.id;
