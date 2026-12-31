SELECT o.id
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id = 1 THEN TRUE
           ELSE o.id < ANY (
               SELECT i.id
               FROM dsl_insub_inner AS i
               WHERE 1 / (i.id - o.id) > 0)
      END
ORDER BY o.id;
