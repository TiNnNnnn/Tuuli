SELECT l.a FROM dsl_bag_pair_left l
JOIN (VALUES (2), (3)) AS r(k) ON r.k / l.a > 0
INTERSECT ALL VALUES (1), (1), (2)
ORDER BY 1;
