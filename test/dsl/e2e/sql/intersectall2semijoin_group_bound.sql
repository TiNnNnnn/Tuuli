SELECT coalesce(k::text,'<null>') FROM (
  SELECT max(b) AS k FROM dsl_bag_pair_left WHERE a=-1
  INTERSECT ALL
  SELECT max(b) FROM dsl_bag_pair_right WHERE a=-1
) AS v;
