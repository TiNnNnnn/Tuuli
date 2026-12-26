WITH c AS MATERIALIZED (
    SELECT id, k, seq, min(payload) OVER (PARTITION BY k ORDER BY seq
        ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS peak
    FROM dsl_window_partitions
)
SELECT id, peak FROM c WHERE seq = 2 ORDER BY id;
