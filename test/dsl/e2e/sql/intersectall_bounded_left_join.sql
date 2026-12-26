SELECT coalesce(k::text, '<null>') FROM (
  SELECT l.a FROM dsl_bag_pair_left l LEFT JOIN (VALUES (2), (2)) AS r(k) ON l.b = r.k
  INTERSECT ALL
  VALUES (1), (1), (2), (NULL::int), (NULL::int)
) AS t(k) ORDER BY k NULLS LAST;
