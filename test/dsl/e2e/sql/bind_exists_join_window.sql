SELECT o.id, sum(CASE WHEN NOT EXISTS (
                     SELECT 1
                     FROM dsl_correlated_exists AS i
                     WHERE i.k = o.id)
                THEN 1 ELSE 0 END) OVER (ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING) AS matched_outer_rows
FROM dsl_insub_outer AS o JOIN dsl_insub_inner AS j ON j.id = o.id
ORDER BY o.id;
