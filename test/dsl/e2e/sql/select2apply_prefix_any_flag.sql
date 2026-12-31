SELECT count(*), dsl_statement_flag_calls()
FROM dsl_insub_outer AS o
WHERE CASE WHEN o.id = 2 THEN o.id < ANY (
              SELECT i.k
              FROM (VALUES (3, 1), (1, 2), (2, 3)) AS i(k, v)
              WHERE dsl_statement_flag(i.v, o.id))
           ELSE FALSE
      END;
