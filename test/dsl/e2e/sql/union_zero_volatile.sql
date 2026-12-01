SELECT count(*), dsl_statement_flag_calls()
FROM (SELECT FROM dsl_eq_pair_left
      UNION SELECT FROM dsl_eq_pair_right WHERE dsl_statement_flag(COALESCE(a, 0), COALESCE(b, 0))) AS u;
