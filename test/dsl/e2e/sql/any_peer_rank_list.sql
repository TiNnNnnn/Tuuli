SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (
    SELECT a
    FROM (SELECT a, rank() OVER w AS n, dense_rank() OVER w AS d
          FROM dsl_bag_pair_right WINDOW w AS (ORDER BY b)) AS r
    WHERE n > d AND d <= 2)
ORDER BY 1;
