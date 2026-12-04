WITH c AS MATERIALIZED (SELECT v, min(10 / (id - 1)) AS n FROM dsl_insub_outer GROUP BY v)
SELECT v, n FROM c WHERE v > 10 ORDER BY v;
