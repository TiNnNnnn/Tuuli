SELECT k FROM (
    SELECT k, v FROM dedup_ranges WHERE k > 0
    UNION
    SELECT k, v FROM dedup_ranges WHERE k < 4
) AS u GROUP BY k ORDER BY k;
