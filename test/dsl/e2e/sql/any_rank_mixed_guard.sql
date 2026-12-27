SELECT l.k
FROM dsl_eq_left AS l
WHERE l.k IN (
    SELECT a
    FROM (SELECT a, rank() OVER w AS n, row_number() OVER w AS pos
          FROM dsl_bag_pair_right WINDOW w AS (ORDER BY b)) AS r
    WHERE n <= 2 AND pos <= 4)
ORDER BY 1;
