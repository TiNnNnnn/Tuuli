SELECT o.k
FROM dsl_eq_left AS o
WHERE o.k < ANY (
    SELECT DISTINCT q.selected
    FROM (
        SELECT s.selected, CASE WHEN s.k = 1 THEN 1 ELSE 0 END AS other
        FROM (
            SELECT k, CASE WHEN k = 2 THEN 2 ELSE 0 END AS selected FROM dsl_eq_right OFFSET 0
        ) AS s OFFSET 0
    ) AS q
    WHERE q.other = 0)
ORDER BY o.k;
