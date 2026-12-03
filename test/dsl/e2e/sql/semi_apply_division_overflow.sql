SELECT o.k
FROM dsl_eq_left AS o
WHERE EXISTS (
    SELECT 1
    FROM dsl_eq_right AS i
    WHERE (CASE WHEN i.k > 0 THEN (-2147483648)::int ELSE i.k END) / (-1) > 0)
ORDER BY o.k;
