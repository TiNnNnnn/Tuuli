SELECT o.id
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id = 1 THEN TRUE
           ELSE o.id < ANY (
               SELECT i.id
               FROM (VALUES (1), (3)) AS i(id)
               WHERE 1 / (o.id - 1) > 0)
      END
ORDER BY o.id;
