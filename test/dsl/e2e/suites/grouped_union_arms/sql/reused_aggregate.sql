SELECT coalesce(k, -1)
FROM (
    SELECT k, count(*) AS s FROM gb_l GROUP BY k
    UNION ALL SELECT k, v FROM gb_r
) AS u
GROUP BY k ORDER BY 1;
