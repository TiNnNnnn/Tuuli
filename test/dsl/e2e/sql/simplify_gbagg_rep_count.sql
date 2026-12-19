SELECT d.k, d.elapsed, d.doc, count(*)
FROM dsl_fd_rep d JOIN dsl_agg_outer a ON a.g <= d.k
GROUP BY d.k, d.elapsed, d.doc ORDER BY d.k;
