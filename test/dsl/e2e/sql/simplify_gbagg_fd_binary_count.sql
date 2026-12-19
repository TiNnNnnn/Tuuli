SELECT d.coded, d.payload, d.fixed_key, count(*)
FROM dsl_fd_binary d JOIN dsl_agg_outer a ON a.g <= d.id
GROUP BY d.coded, d.payload, d.fixed_key ORDER BY d.coded;
