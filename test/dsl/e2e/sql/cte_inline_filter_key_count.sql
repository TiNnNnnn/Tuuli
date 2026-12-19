WITH c AS MATERIALIZED (
    SELECT parent_id, count(id) AS n FROM dsl_fk_child GROUP BY parent_id
)
SELECT parent_id, n FROM c WHERE parent_id >= 10 ORDER BY parent_id;
