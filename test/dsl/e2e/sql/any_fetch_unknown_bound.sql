SELECT case_id
FROM dsl_notin_outer
WHERE x < ANY (SELECT k FROM dsl_eq_right LIMIT 9223372036854775807)
ORDER BY case_id;
