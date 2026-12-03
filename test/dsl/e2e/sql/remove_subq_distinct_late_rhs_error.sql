SELECT o.id
FROM dsl_insub_outer AS o
WHERE o.id = 1 AND o.id < ANY (
    SELECT DISTINCT 10 / (2 - i.id)
    FROM dsl_insub_outer AS i
    WHERE i.id >= o.id);
