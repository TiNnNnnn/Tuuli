SELECT o.id, CASE WHEN o.id = 1 THEN TRUE
                  ELSE o.id < ALL (
                      SELECT i.id
                      FROM (VALUES (NULL::int), (3)) AS i(id)
                      WHERE 1 / (o.id - 1) > 0)
             END AS flag
FROM dsl_insub_outer AS o
ORDER BY o.id;
