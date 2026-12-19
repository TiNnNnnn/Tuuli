SELECT d.zone_key, count(*)
FROM dsl_fd_zone d JOIN dsl_agg_outer a ON a.g <= d.id
GROUP BY d.zone_key, d.absolute_key ORDER BY d.zone_key;
