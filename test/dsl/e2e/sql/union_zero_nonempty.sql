SELECT count(*) FROM (SELECT FROM dsl_eq_pair_left WHERE a < -10000
  UNION SELECT FROM dsl_eq_pair_right UNION SELECT FROM dsl_eq_pair_left) AS u;
