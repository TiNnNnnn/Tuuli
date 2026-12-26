SELECT l.k, r.k,
       l.ctid IS NOT NULL AS left_present, r.ctid IS NOT NULL AS right_present,
       l.tableoid = 'dsl_eq_left'::regclass AS left_table,
       r.tableoid = 'dsl_eq_right'::regclass AS right_table
FROM dsl_eq_left AS l FULL JOIN dsl_eq_right AS r ON l.k = r.k
ORDER BY l.k NULLS LAST, r.k NULLS LAST;
