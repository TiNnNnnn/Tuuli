SELECT q.id, NOT q.inner_value AS first_dependent,
       q.v > 15 AS first_move, q.inner_value IS FALSE AS second_dependent,
       q.v < 25 AS second_move
FROM (
    SELECT id, v, v > 5 AS inner_value
    FROM (VALUES (1, 10), (2, 20), (3, 30)) AS vrows(id, v)
) AS q
ORDER BY q.id;
