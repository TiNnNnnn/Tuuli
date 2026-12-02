SELECT l.a FROM dsl_bag_pair_left l CROSS JOIN dsl_bag_pair_right r GROUP BY l.a,r.a
INTERSECT ALL VALUES (1), (1)
ORDER BY 1;
