SELECT o.id, q.g, q.n, q.nulls
FROM dsl_insub_outer AS o
CROSS JOIN LATERAL (
    SELECT i.g, count(42) AS n, count(NULL::int) AS nulls
    FROM (VALUES (1),(1),(2),(3)) AS i(g)
    GROUP BY i.g
    HAVING i.g = o.id) AS q
ORDER BY o.id;
