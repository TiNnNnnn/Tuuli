SELECT o.id FROM dsl_insub_outer AS o
WHERE o.v = (
    SELECT max(i.payload)
    FROM dsl_correlated_exists AS i
    JOIN dsl_agg_outer AS j ON j.g = i.k AND j.g <= o.id
)
ORDER BY o.id;
