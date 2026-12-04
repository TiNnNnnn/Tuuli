SELECT o.case_id
FROM dsl_notin_outer AS o
WHERE EXISTS (
    SELECT FROM dsl_notin_inner AS i
    WHERE i.set_id = o.set_id
    GROUP BY ()
    HAVING count(*) > 0 AND count(i.y) = count(*)
)
ORDER BY o.case_id;
