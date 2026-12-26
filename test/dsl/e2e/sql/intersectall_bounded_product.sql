SELECT coalesce(k::text, '<null>') FROM (
  SELECT l.a FROM dsl_bag_pair_left l CROSS JOIN (VALUES (1), (1)) AS r(k)
  INTERSECT ALL
  VALUES (1), (1), (2), (NULL::int), (NULL::int)
) AS t(k) ORDER BY k NULLS LAST;
