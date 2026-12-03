SELECT c.k1, c.k2, min(c.id) AS first_id
FROM dsl_composite_fk_child c JOIN dsl_composite_fk_parent p
  ON c.k2 = p.k2 AND c.k1 = p.k1
GROUP BY c.k1, c.k2
HAVING min(c.id) > 1
ORDER BY c.k1, c.k2;
