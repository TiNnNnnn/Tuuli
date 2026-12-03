SELECT g, v FROM dsl_agg_outer WHERE v IS NOT NULL
GROUP BY g, v ORDER BY g, v;
