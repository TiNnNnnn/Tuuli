SELECT o.id
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id = 3 THEN (
    SELECT i.payload FROM dsl_correlated_exists AS i
    WHERE i.k = o.id OR i.k IS NULL) ELSE o.v END > 0
ORDER BY o.id;
