SELECT o.k
FROM dsl_eq_left AS o
WHERE o.k < ANY (
    SELECT DISTINCT q.selected
    FROM (
        SELECT s.selected, s.k % 2 AS other
        FROM (
            SELECT k, (CASE WHEN k = 4 THEN 2147483647 ELSE k END) + 1 AS selected FROM dsl_eq_right OFFSET 0
        ) AS s OFFSET 0
    ) AS q
    WHERE q.other = 0)
ORDER BY o.k;
