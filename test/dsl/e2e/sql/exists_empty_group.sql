SELECT o.case_id,
       EXISTS (SELECT FROM dsl_eq_empty_pair_left i WHERE i.a = o.set_id GROUP BY ()),
       NOT EXISTS (SELECT FROM dsl_eq_empty_pair_left i WHERE i.a = o.set_id GROUP BY ()),
       EXISTS (SELECT FROM dsl_eq_empty_pair_left i WHERE i.a = o.set_id GROUP BY () HAVING false)
FROM dsl_notin_outer o
ORDER BY o.case_id;
