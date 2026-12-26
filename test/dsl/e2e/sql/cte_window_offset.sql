WITH c AS MATERIALIZED (
    SELECT id, k, max(payload) OVER (PARTITION BY k ORDER BY seq
        ROWS BETWEEN (-1) PRECEDING AND CURRENT ROW) AS peak
    FROM dsl_window_partitions
)
SELECT id, peak FROM c WHERE k = 1 ORDER BY id;
