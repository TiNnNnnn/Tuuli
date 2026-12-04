SELECT case_id FROM dsl_notin_outer WHERE x < ALL (
    SELECT id FROM dsl_notin_tag ORDER BY id DESC NULLS LAST LIMIT 2
) ORDER BY case_id;
