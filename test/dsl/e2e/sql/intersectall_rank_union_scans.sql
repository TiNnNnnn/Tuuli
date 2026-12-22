(SELECT a FROM dsl_bag_pair_left UNION ALL SELECT a FROM dsl_bag_pair_right)
INTERSECT ALL VALUES (1), (1), (1), (2), (NULL::int), (NULL::int)
ORDER BY 1 NULLS LAST;
