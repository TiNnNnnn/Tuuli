SELECT o.id FROM dsl_insub_outer AS o
WHERE o.v = (
    SELECT max(i.payload)
    FROM (SELECT k, payload FROM dsl_correlated_exists WHERE k <= o.id) i
    LEFT JOIN dsl_agg_outer AS j ON j.g = i.k AND j.v IS NOT NULL
)
ORDER BY o.id;
