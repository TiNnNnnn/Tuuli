SELECT coalesce(k::text, '<null>') FROM (
  SELECT l.a FROM dsl_bag_pair_left l WHERE l.b IN (SELECT b FROM dsl_bag_pair_right)
  INTERSECT ALL
  VALUES (1), (1), (2), (NULL::int), (NULL::int)
) AS t(k) ORDER BY k NULLS LAST;
