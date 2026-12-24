SELECT case_id FROM dsl_notin_outer WHERE x < ANY (
    SELECT s.parent_id FROM (
        SELECT parent_id FROM dsl_fk_child
        ORDER BY parent_id ASC NULLS FIRST LIMIT 1
    ) AS s
    WHERE s.parent_id > 10
) ORDER BY case_id;
