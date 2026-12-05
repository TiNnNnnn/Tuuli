SELECT coalesce(k, -1) FROM (
    SELECT k FROM grouped_left GROUP BY k
    UNION ALL SELECT k FROM grouped_right
    UNION ALL SELECT k FROM grouped_left
) u GROUP BY k ORDER BY 1;
