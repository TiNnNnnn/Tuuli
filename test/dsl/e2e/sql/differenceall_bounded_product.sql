SELECT coalesce(k::text, '<null>') FROM (
  VALUES (1), (2), (3), (NULL::int), (NULL::int), (NULL::int)
  EXCEPT ALL
  SELECT l.a FROM dsl_bag_pair_left l CROSS JOIN (VALUES (1), (1)) AS r(k)
) AS t(k) ORDER BY k NULLS LAST;
