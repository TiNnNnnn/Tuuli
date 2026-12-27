SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (
    SELECT a
    FROM (SELECT a, dense_rank() OVER (ORDER BY b) AS n
          FROM dsl_bag_pair_right) AS r
    WHERE n <= 2)
ORDER BY 1;
