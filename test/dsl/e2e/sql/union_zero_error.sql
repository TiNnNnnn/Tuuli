SELECT count(*) FROM (SELECT FROM dsl_eq_pair_left
  UNION SELECT FROM dsl_eq_pair_right WHERE 42 / (a - a) > 0) AS u;
