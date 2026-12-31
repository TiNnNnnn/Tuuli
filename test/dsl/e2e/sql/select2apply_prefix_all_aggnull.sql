SELECT o.id
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id = 2 THEN o.id < ALL (
              SELECT i.v
              FROM (SELECT max(a) AS v FROM dsl_eq_empty_pair_left) AS i
              WHERE 1 / (i.v - o.id) <> 0)
           ELSE FALSE
      END
ORDER BY o.id;
