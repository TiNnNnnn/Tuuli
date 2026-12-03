SELECT g, max(v)
FROM (SELECT g, v FROM agg_input GROUP BY g, v HAVING sum(v) > 0) AS groups
GROUP BY g ORDER BY g;
