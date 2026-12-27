SELECT l.k1, l.k2
FROM dsl_composite_fk_parent AS l
WHERE EXISTS (SELECT 1 FROM dsl_composite_fk_parent AS r WHERE r.k2 = l.k1 AND r.k1 = l.k2)
ORDER BY l.k1, l.k2;
