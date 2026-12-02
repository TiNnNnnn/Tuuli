SELECT o.id FROM dsl_insub_outer AS o
WHERE EXISTS (
    SELECT 1 FROM dsl_fk_child AS b
    WHERE b.id = o.id AND NOT EXISTS (
        SELECT 1 FROM dsl_correlated_exists AS c
        WHERE c.k = o.id AND c.payload = b.parent_id))
ORDER BY o.id;
