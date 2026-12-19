SELECT d.k, d.elapsed, d.doc
FROM dsl_fd_rep d
GROUP BY d.k, d.elapsed, d.doc ORDER BY d.k;
