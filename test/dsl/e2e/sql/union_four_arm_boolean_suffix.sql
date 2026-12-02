SELECT k,v FROM (
  SELECT a AS k,b AS v FROM dsl_eq_pair_left WHERE a=1
  UNION SELECT a,a FROM dsl_eq_pair_right WHERE a=2
  UNION SELECT b,a FROM dsl_eq_pair_left WHERE a=1
  UNION SELECT b,a FROM dsl_eq_pair_right WHERE a IS NULL OR b IS NULL
) u ORDER BY k,v;
