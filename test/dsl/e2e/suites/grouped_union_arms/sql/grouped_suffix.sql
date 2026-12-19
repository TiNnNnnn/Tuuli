SELECT coalesce(k, -1)
FROM (
    SELECT k, v FROM gb_l GROUP BY k, v
    UNION ALL SELECT k, v FROM gb_r
    UNION ALL SELECT k, v FROM gb_l
    UNION ALL SELECT k, v FROM gb_r
) AS u
GROUP BY k ORDER BY 1;
