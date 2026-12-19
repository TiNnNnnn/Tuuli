SELECT o.k FROM dsl_eq_left AS o
WHERE NOT EXISTS (
    SELECT 1 FROM dsl_eq_right AS i WHERE 10 / (i.k - i.k) > 0
)
ORDER BY o.k;
