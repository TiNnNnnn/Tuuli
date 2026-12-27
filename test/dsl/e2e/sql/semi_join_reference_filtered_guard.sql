SELECT c.id
FROM dsl_fk_child AS c
WHERE c.parent_id IN (SELECT p.id FROM dsl_fk_parent AS p WHERE p.payload = 100)
ORDER BY c.id;
