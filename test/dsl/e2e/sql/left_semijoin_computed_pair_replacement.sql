SELECT l.a, l.b
FROM dsl_bag_pair_left AS l
WHERE EXISTS (
    SELECT 1
    FROM (SELECT COALESCE(r.a, 1) AS x, COALESCE(r.b, 2) AS y
          FROM dsl_bag_pair_right AS r) AS s
    WHERE l.a = s.x AND l.b = s.y)
ORDER BY l.a, l.b;
