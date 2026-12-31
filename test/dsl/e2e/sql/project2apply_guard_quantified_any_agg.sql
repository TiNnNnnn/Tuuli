SELECT o.id, CASE WHEN o.id = 1 THEN TRUE
                  ELSE o.id < ANY (
                      SELECT i.id
                      FROM (SELECT max(a) AS id FROM dsl_eq_empty_pair_left) AS i
                      WHERE 1 / (o.id - 1) > 0)
             END AS flag
FROM dsl_insub_outer AS o
ORDER BY o.id;
