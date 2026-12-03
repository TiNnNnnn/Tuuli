SELECT coalesce(k::text, '<null>') FROM (
  SELECT k FROM (
    SELECT l.a AS k, r.a AS j
    FROM dsl_bag_pair_left l CROSS JOIN dsl_bag_pair_right r
    ORDER BY l.a NULLS LAST, r.a NULLS LAST LIMIT 100
  ) AS bounded GROUP BY k, j
  INTERSECT ALL VALUES (1), (1), (2), (2), (NULL::int), (NULL::int)
) AS matches ORDER BY k NULLS LAST;
