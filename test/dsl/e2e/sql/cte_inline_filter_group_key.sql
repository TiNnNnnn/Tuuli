WITH c AS MATERIALIZED (SELECT v, min(id) AS n FROM dsl_insub_outer GROUP BY v)
SELECT v, n FROM c WHERE v > 10 ORDER BY v;
