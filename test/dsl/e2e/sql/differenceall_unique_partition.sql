SELECT coalesce(a::text, '<null>'), coalesce(b::text, '<null>') FROM (
  VALUES (1,1), (1,1), (2,1), (3,1), (NULL::int,NULL::int), (NULL::int,NULL::int)
  EXCEPT ALL
  SELECT l.a, r.a FROM dsl_bag_pair_left l CROSS JOIN dsl_bag_pair_right r GROUP BY l.a, r.a
) AS t(a,b) ORDER BY a NULLS LAST, b NULLS LAST;
