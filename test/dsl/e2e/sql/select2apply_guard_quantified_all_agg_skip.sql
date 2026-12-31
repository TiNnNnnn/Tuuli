SELECT o.id
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id = 1 THEN TRUE
           ELSE o.id < ALL (
               SELECT i.id
               FROM (SELECT max(id) AS id FROM dsl_insub_inner) AS i
               WHERE 1 / (o.id - 1) > 0)
      END
ORDER BY o.id;
