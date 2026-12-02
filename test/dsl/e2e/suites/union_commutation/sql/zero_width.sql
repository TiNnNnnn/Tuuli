SELECT count(*) FROM (
    SELECT FROM dsl_insub_inner a
    UNION
    SELECT FROM dsl_insub_inner b
) AS u;
