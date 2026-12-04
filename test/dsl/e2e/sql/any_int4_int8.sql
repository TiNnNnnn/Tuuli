SELECT case_id FROM dsl_notin_outer WHERE x < ANY (
    SELECT v FROM dsl_integer_width ORDER BY id DESC NULLS LAST LIMIT 2
) ORDER BY case_id;
