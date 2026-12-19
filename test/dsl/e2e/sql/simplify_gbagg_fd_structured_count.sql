SELECT d.items, d.span, d.label, count(*)
FROM dsl_fd_structured d JOIN dsl_agg_outer a ON a.g <= d.id
GROUP BY d.items, d.span, d.label ORDER BY d.items;
