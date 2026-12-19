SELECT o.g
FROM dsl_agg_outer AS o
WHERE NOT EXISTS (
    SELECT count(DISTINCT i.v)
    FROM dsl_agg_outer AS i
    WHERE i.g = o.g
    GROUP BY i.v
    HAVING count(DISTINCT i.v) > 0::bigint)
ORDER BY o.g;
