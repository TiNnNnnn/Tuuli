SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (
    SELECT a
    FROM (SELECT x.a, rank() OVER (ORDER BY x.b) AS n
          FROM dsl_bag_pair_right x CROSS JOIN dsl_bag_pair_left y) AS r
    WHERE n <= 2)
ORDER BY 1;
