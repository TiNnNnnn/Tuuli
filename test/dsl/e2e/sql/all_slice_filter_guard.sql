SELECT case_id FROM dsl_notin_outer WHERE x < ALL (
    SELECT s.parent_id FROM (
        SELECT id, parent_id FROM dsl_fk_child
        ORDER BY parent_id ASC NULLS FIRST LIMIT 1
    ) AS s
    WHERE s.id = 1
) ORDER BY case_id;
