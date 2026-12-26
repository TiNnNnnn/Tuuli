WITH c AS MATERIALIZED (
    SELECT id, k, max(payload) OVER (PARTITION BY k) AS peak
    FROM dsl_window_partitions WHERE id > 0
)
SELECT id, peak FROM c WHERE k = 1 ORDER BY id;
