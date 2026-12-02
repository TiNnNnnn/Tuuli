SELECT q.id, NOT q.inner_value AS first_dependent,
       q.v > 15 AS first_move, q.inner_value IS FALSE AS second_dependent,
       q.v < 25 AS second_move
FROM (SELECT id, v, v > 5 AS inner_value FROM dsl_insub_outer) AS q
ORDER BY q.id;
