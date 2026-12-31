SELECT o.id,
       CASE WHEN o.id = 2 THEN o.id < ALL (
              SELECT i.k
              FROM (VALUES (NULL::int, 3), (2, 2)) AS i(k, v)
              WHERE 1 / (i.v - o.id) <> 0)
           ELSE FALSE
      END AS flag
FROM dsl_insub_outer AS o
ORDER BY o.id;
