SELECT o.id,
       sum((SELECT max(i.a) FROM dsl_eq_empty_pair_left AS i)) OVER (
           ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING) AS total
FROM dsl_insub_outer AS o
ORDER BY o.id;
