SELECT o.id, (SELECT i.v FROM (VALUES (1, 6), (1, 6)) AS i(k, v)
              WHERE i.k = o.id) AS v
FROM dsl_insub_outer AS o ORDER BY o.id;
