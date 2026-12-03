SELECT q.x
FROM (SELECT 10 / (v - v) AS x FROM dsl_agg_outer GROUP BY 1) AS q
GROUP BY q.x ORDER BY q.x;
