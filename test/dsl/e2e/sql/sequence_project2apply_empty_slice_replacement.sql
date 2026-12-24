SELECT o.id,
       sum((SELECT b FROM dsl_bag_pair_left ORDER BY a, b LIMIT 0)) OVER (
           ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING) AS total
FROM dsl_insub_outer AS o
ORDER BY o.id;
