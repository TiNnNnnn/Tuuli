SELECT o.id, q.k, q.n
FROM dsl_insub_outer AS o
CROSS JOIN LATERAL (
    SELECT i.k, count(*) AS n
    FROM dsl_window_partitions AS i
    WHERE i.seq > 0
    GROUP BY i.k
    HAVING i.k = o.id) AS q
ORDER BY o.id;
