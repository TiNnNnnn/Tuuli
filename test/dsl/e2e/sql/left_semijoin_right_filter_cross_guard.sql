SELECT l.k
FROM dsl_eq_left AS l
WHERE EXISTS (
    SELECT r.a
    FROM dsl_bag_pair_right AS r
    WHERE l.k = r.a AND l.k <= r.b)
ORDER BY l.k;
