SELECT k FROM (
    SELECT k FROM grouped_left GROUP BY k
    UNION ALL SELECT k FROM grouped_right
    UNION ALL SELECT 12 / (k - 1) FROM grouped_left
) u GROUP BY k ORDER BY k;
