SELECT o.case_id
FROM dsl_notin_outer AS o
WHERE o.case_id > ANY (
    SELECT i.y
    FROM dsl_notin_inner AS i
    GROUP BY i.set_id, i.y)
ORDER BY o.case_id;
