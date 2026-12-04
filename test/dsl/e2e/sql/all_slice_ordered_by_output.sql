SELECT case_id
FROM dsl_notin_outer
WHERE x < ALL (
    SELECT k FROM (VALUES (NULL::int),(3),(1),(3)) v(k)
    ORDER BY k DESC NULLS LAST LIMIT 2
)
ORDER BY case_id;
