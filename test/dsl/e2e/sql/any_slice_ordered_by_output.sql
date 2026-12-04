SELECT case_id
FROM dsl_notin_outer
WHERE x < ANY (
    SELECT k FROM (VALUES (NULL::int),(3),(1),(3)) v(k)
    ORDER BY k ASC NULLS FIRST LIMIT 2 OFFSET 1
)
ORDER BY case_id;
