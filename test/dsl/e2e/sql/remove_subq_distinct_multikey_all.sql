SELECT o.case_id
FROM dsl_notin_outer AS o
WHERE o.x <> ALL (
    SELECT i.y
    FROM dsl_notin_inner AS i
    WHERE o.set_id > 1 AND i.set_id >= o.set_id
    GROUP BY i.set_id, i.y)
ORDER BY o.case_id;
