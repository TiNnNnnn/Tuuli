SELECT o.g
FROM dsl_agg_outer AS o
WHERE NOT EXISTS (
    SELECT count(i.id)
    FROM (SELECT id, parent_id FROM dsl_fk_child
          UNION ALL SELECT id, parent_id FROM dsl_fk_child) AS i
    WHERE i.parent_id = o.v
    GROUP BY i.id
    HAVING count(i.id) = 2::bigint)
ORDER BY o.g;
