WITH c AS MATERIALIZED (
    SELECT id, k, max(payload) OVER (PARTITION BY k) AS peak
    FROM dsl_window_partitions
)
SELECT id, peak FROM c WHERE k >= 1 AND peak > 2 AND k < 3 ORDER BY id;
