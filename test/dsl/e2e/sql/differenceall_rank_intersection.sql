SELECT coalesce(k::text, '<null>') FROM (
  VALUES (1), (1), (2), (NULL::int), (NULL::int)
  EXCEPT ALL
  (VALUES (1), (1), (2), (NULL::int) INTERSECT ALL VALUES (1), (NULL::int), (3))
) AS remaining(k) ORDER BY k NULLS LAST;
