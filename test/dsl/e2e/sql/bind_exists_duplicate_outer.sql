SELECT o.k, EXISTS (SELECT 1 FROM dsl_eq_right AS i WHERE i.k = o.k) AS hit
FROM dsl_eq_left AS o
ORDER BY o.k;
