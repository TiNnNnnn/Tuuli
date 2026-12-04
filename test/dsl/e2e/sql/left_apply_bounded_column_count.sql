SELECT o.id, q.g, q.n
FROM dsl_insub_outer AS o
LEFT JOIN LATERAL (
    SELECT i.g, count(i.v) AS n
    FROM (VALUES (1,1),(1,NULL),(1,1),(2,NULL),(4,1)) AS i(g,v)
    GROUP BY i.g
    HAVING i.g = o.id) AS q ON true
ORDER BY o.id;
