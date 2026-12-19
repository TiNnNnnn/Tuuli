SELECT k FROM (
    SELECT id AS k, 1 / (2 - id) AS v FROM dedup_left WHERE id > 0
    UNION
    SELECT id AS k, 0 AS v FROM dedup_right WHERE id < 5
) AS u GROUP BY k ORDER BY k;
