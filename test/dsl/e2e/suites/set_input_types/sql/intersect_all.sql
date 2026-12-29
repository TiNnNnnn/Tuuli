SELECT trim_scale(a)::text, b
FROM (
    SELECT a, b FROM dsl_numeric_pair_left
    INTERSECT ALL
    SELECT a, b FROM dsl_numeric_pair_right
) AS result
ORDER BY result.a NULLS LAST, b;
