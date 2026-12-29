SELECT count(*), dsl_statement_flag_calls()
FROM dsl_insub_outer AS o
WHERE COALESCE(NULLIF(o.id = 2, FALSE), (SELECT dsl_statement_flag(i.id, o.id)
       FROM dsl_insub_inner AS i WHERE i.id = 1));
