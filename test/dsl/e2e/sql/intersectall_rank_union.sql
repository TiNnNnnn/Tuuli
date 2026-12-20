SELECT coalesce(k::text, '<null>') FROM (
  (VALUES (1), (NULL::int) UNION ALL VALUES (1), (2) UNION ALL VALUES (NULL::int), (1))
  INTERSECT ALL VALUES (1), (1), (NULL::int), (NULL::int), (3)
) AS matches(k) ORDER BY k NULLS LAST;
