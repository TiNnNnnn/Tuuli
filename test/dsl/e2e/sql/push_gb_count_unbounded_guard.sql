SELECT c.a, c.b, count(c.a)
FROM dsl_bag_pair_left c JOIN dsl_notin_tag p ON c.a = p.id AND c.b >= p.id
GROUP BY c.a, c.b
ORDER BY c.a, c.b;
