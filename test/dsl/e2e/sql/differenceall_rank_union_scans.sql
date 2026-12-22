VALUES (10), (10), (10), (10), (10), (20), (NULL::int)
EXCEPT ALL
(SELECT parent_id FROM dsl_fk_child UNION ALL SELECT parent_id FROM dsl_fk_child)
ORDER BY 1 NULLS LAST;
