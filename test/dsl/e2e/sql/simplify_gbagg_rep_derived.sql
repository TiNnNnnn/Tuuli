SELECT d.elapsed = interval '1 month' AS same_month, d.k
FROM (SELECT elapsed, min(k) AS k FROM dsl_fd_rep GROUP BY elapsed) AS d
JOIN dsl_agg_outer a ON a.g <= d.k
GROUP BY d.elapsed, d.k ORDER BY d.k;
