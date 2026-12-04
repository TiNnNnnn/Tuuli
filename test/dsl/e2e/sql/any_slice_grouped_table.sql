SELECT case_id FROM dsl_notin_outer WHERE x < ANY (
    SELECT y FROM dsl_notin_inner GROUP BY y ORDER BY y DESC NULLS LAST LIMIT 2
) ORDER BY case_id;
