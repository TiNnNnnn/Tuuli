SELECT o.case_id,
       (SELECT count(i.set_id) FROM dsl_notin_inner i
        WHERE i.set_id = o.set_id GROUP BY o.set_id)
FROM dsl_notin_outer o
ORDER BY o.case_id;
