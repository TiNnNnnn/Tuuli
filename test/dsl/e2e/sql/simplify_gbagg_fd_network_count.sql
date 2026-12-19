SELECT d.addr, d.prefix, count(*)
FROM dsl_fd_network d JOIN dsl_agg_outer a ON a.g <= d.id
GROUP BY d.addr, d.prefix ORDER BY d.addr;
