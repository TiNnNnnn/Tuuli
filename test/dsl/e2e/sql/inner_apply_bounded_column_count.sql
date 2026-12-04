SELECT o.id, q.g, q.n
FROM dsl_insub_outer AS o
CROSS JOIN LATERAL (
    SELECT i.g, count(i.v) AS n
    FROM (VALUES (1,1),(1,NULL),(1,1),(2,NULL),(3,1)) AS i(g,v)
    GROUP BY i.g
    HAVING i.g = o.id) AS q
ORDER BY o.id;
