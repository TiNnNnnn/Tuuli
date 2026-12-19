SELECT count(*)
FROM (
    SELECT id, 1 AS arm FROM dsl_insub_inner WHERE id = 1
    UNION ALL
    SELECT id, 2 AS arm FROM dsl_insub_outer WHERE id = 1
) AS u
JOIN dsl_insub_outer AS q ON dsl_next_flag(u.id, q.v);
