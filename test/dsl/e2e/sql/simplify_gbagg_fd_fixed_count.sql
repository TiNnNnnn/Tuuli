SELECT d.narrow, d.wide, d.hw, count(*)
FROM dsl_fd_fixed d JOIN dsl_agg_outer a ON a.g <= d.id
GROUP BY d.narrow, d.wide, d.hw, d.amount ORDER BY d.narrow;
