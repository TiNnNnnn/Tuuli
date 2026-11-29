SELECT 'large' AS kind, id FROM (
    SELECT id FROM dsl_fk_parent ORDER BY id LIMIT 9223372036854775807 OFFSET 1
) AS large_limit
UNION ALL
SELECT 'null', id FROM (
    SELECT id FROM dsl_fk_parent ORDER BY id LIMIT NULL OFFSET 1
) AS null_limit
UNION ALL
SELECT 'zero', id FROM (
    SELECT id FROM dsl_fk_parent ORDER BY id LIMIT 0 OFFSET 1
) AS zero_limit
ORDER BY kind, id;
