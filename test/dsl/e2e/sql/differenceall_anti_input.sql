SELECT coalesce(k::text, '<null>') FROM (
  VALUES (1), (2), (3), (NULL::int), (NULL::int), (NULL::int)
  EXCEPT ALL
  SELECT l.a FROM dsl_bag_pair_left l WHERE NOT EXISTS (SELECT 1 FROM dsl_bag_pair_right r WHERE l.b = r.b)
) AS t(k) ORDER BY k NULLS LAST;
