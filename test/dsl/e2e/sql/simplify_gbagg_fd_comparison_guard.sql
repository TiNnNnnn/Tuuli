SELECT d.empno, d.doc_key FROM dsl_fd_document d
JOIN dsl_agg_outer a ON a.g = d.empno
GROUP BY d.empno, d.doc_key ORDER BY d.empno;
