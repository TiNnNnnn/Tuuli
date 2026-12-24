SELECT sum((SELECT b FROM dsl_bag_pair_left ORDER BY a, b LIMIT 0)) AS total
FROM dsl_insub_outer;
