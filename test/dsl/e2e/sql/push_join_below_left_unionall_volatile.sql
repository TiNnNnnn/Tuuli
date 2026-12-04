SELECT count(DISTINCT q.token)
FROM (
    SELECT id FROM dsl_insub_inner WHERE id = 1
    UNION ALL
    SELECT id FROM dsl_insub_outer WHERE id = 1
) AS u
JOIN (
    SELECT id, dsl_next_token(id, v) AS token
    FROM dsl_insub_outer WHERE id = 1 OFFSET 0
) AS q ON u.id = q.id;
