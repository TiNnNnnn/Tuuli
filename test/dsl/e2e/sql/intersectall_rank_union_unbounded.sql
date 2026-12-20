SELECT k FROM (
  SELECT l.a AS k FROM dsl_bag_pair_left l CROSS JOIN dsl_bag_pair_right r
  UNION ALL VALUES (1)
) AS expanded INTERSECT ALL VALUES (1), (1) ORDER BY 1;
