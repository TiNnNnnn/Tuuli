SELECT o.id, NOT EXISTS (
    SELECT 1
    FROM (SELECT id FROM dsl_insub_outer ORDER BY id LIMIT 2) AS i
    WHERE 10 / (2 - i.id) > o.id
) AS hit
FROM dsl_insub_outer AS o
ORDER BY o.id;
