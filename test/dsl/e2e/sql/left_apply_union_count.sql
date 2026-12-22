SELECT o.id, q.g, q.n
FROM dsl_insub_outer AS o
LEFT JOIN LATERAL (
    SELECT i.g, count(*) AS n
    FROM (SELECT a AS g FROM dsl_bag_pair_left
          UNION ALL SELECT a FROM dsl_bag_pair_right) AS i
    GROUP BY i.g
    HAVING i.g = o.id) AS q ON true
ORDER BY o.id;
