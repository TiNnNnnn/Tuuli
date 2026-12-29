SELECT count(*), dsl_statement_flag_calls()
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id > 1 THEN (SELECT dsl_statement_flag(i.id, 1)
       FROM dsl_insub_inner AS i WHERE i.id = 1) ELSE TRUE END;
