SELECT count(*), dsl_statement_flag_calls()
FROM (SELECT min(parent_id) AS k FROM dsl_fk_child) AS l
WHERE EXISTS (
    SELECT 1 FROM dsl_insub_inner WHERE dsl_statement_flag(l.k, 1));
