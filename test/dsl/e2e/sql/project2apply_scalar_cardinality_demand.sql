SELECT o.id,
       (SELECT i.payload FROM dsl_correlated_exists AS i WHERE i.k < o.id)
FROM dsl_insub_outer AS o
WHERE o.id <= 2
ORDER BY o.id;
