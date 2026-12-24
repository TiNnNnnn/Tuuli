SELECT count(*) OVER w,
       count(o.a) OVER w,
       sum((SELECT max(i.payload) FROM dsl_correlated_exists AS i HAVING min(i.payload) > 100)) OVER w
FROM dsl_bag_pair_left AS o
WINDOW w AS (ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING);
