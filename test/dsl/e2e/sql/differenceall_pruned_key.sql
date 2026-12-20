VALUES (10), (10), (10), (20), (NULL::int)
EXCEPT ALL
SELECT parent_id FROM dsl_fk_child WHERE parent_id > 0
ORDER BY 1 NULLS LAST;
