SELECT id FROM dsl_integer_width WHERE v > ALL (
    SELECT id FROM dsl_notin_tag ORDER BY id DESC NULLS LAST LIMIT 2
) ORDER BY id;
