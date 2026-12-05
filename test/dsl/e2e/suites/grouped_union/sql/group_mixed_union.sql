SELECT coalesce(k, -1) FROM (
    SELECT k FROM grouped_left GROUP BY k
    UNION SELECT k FROM grouped_right
    UNION SELECT k FROM grouped_left
) u GROUP BY k ORDER BY 1;
