SELECT c.id
FROM dsl_composite_fk_child AS c
WHERE EXISTS (
    SELECT 1 FROM dsl_composite_fk_parent AS p
    WHERE p.k1 = c.k1
      AND c.k2 = p.k2
      AND p.payload = c.id
)
ORDER BY c.id;
