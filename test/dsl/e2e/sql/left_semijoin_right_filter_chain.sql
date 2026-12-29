SELECT l.k
FROM dsl_eq_left AS l
WHERE EXISTS (
    SELECT r.a
    FROM dsl_bag_pair_right AS r
    WHERE l.k = r.a AND r.b < 2)
ORDER BY l.k;
