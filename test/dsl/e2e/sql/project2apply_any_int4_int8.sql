SELECT o.case_id,
       o.x < ANY (SELECT i.v FROM dsl_integer_width AS i WHERE i.id = o.set_id)
FROM dsl_notin_outer AS o
ORDER BY o.case_id;
