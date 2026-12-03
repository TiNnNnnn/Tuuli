SELECT q.g FROM (
    SELECT g, 10 / (v - v) AS x FROM dsl_agg_outer
    GROUP BY g, 10 / (v - v)
) q GROUP BY q.g ORDER BY q.g;
