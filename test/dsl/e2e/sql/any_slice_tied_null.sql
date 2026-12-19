SELECT case_id FROM dsl_notin_outer WHERE x < ANY (
    SELECT a FROM dsl_nullable_unique ORDER BY a ASC NULLS FIRST LIMIT 1
) ORDER BY case_id;
