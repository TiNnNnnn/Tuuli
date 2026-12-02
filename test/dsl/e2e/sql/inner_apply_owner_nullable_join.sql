SELECT o.id FROM dsl_insub_outer AS o
WHERE o.v = (
    SELECT max(i.payload)
    FROM dsl_correlated_exists AS i
    LEFT JOIN (SELECT g, v FROM dsl_agg_outer WHERE g <= o.id) AS j ON j.g = i.k
)
ORDER BY o.id;
