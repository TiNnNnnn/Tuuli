SELECT o.id
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id = 2 THEN o.id < ANY (
              SELECT i.k
              FROM (VALUES (2, 2), (3, 3)) AS i(k, v)
              WHERE 1 / (i.v - o.id) <> 0)
           ELSE FALSE
      END
ORDER BY o.id;
