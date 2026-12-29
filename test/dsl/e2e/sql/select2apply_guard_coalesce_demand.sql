SELECT o.id
FROM dsl_insub_outer AS o
WHERE COALESCE(NULLIF(o.id, 1), (
    SELECT i.payload FROM dsl_correlated_exists AS i
    WHERE i.k = o.id OR i.k IS NULL)) > 0
ORDER BY o.id;
