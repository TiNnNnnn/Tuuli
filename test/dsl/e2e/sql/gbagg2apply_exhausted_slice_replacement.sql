SELECT sum((SELECT b FROM dsl_bag_pair_left ORDER BY b DESC NULLS LAST LIMIT 1 OFFSET 8)) AS total
FROM dsl_insub_outer;
