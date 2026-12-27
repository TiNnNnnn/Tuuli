SELECT d.k, o.ctid IS NOT NULL AS has_tid,
       o.tableoid = 'dsl_insub_outer'::regclass AS same_table
FROM (SELECT DISTINCT k FROM dsl_eq_left) AS d
JOIN dsl_insub_outer AS o ON d.k = o.id
ORDER BY d.k;
