SELECT case_id
FROM dsl_notin_outer
WHERE x < ALL (SELECT k FROM (VALUES (1),(NULL::int),(3)) v(k) LIMIT 2)
ORDER BY case_id;
