SELECT coalesce(k::text, '<null>') FROM (
  SELECT c.id FROM dsl_fk_child c JOIN dsl_fk_parent p ON p.id = c.parent_id
  INTERSECT ALL
  SELECT k FROM (VALUES (1), (1), (3), (NULL::int)) AS x(k)
) AS q(k) ORDER BY k NULLS LAST;
