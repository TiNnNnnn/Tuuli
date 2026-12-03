WITH c AS MATERIALIZED (
    SELECT id FROM dsl_insub_outer
    INTERSECT ALL SELECT id FROM dsl_insub_inner
)
SELECT id FROM c WHERE id > 1 ORDER BY id;
