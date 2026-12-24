SELECT case_id FROM dsl_notin_outer WHERE case_id < ALL (
    SELECT parent_id % 7 FROM dsl_fk_child ORDER BY parent_id ASC NULLS FIRST LIMIT 1
) ORDER BY case_id;
