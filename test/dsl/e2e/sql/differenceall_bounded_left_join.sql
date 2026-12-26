SELECT coalesce(k::text, '<null>') FROM (
  VALUES (1), (2), (3), (NULL::int), (NULL::int), (NULL::int)
  EXCEPT ALL
  SELECT l.a FROM dsl_bag_pair_left l LEFT JOIN (VALUES (2), (2)) AS r(k) ON l.b = r.k
) AS t(k) ORDER BY k NULLS LAST;
