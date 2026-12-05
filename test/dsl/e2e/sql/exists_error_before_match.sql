SELECT o.id
FROM dsl_insub_outer AS o
WHERE EXISTS (
    SELECT 1
    FROM (SELECT id FROM dsl_insub_outer ORDER BY id DESC LIMIT 2) AS i
    WHERE 10 / (2 - i.id) > o.id
)
ORDER BY o.id;
