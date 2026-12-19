SELECT count(*), dsl_statement_flag_calls()
FROM (
    SELECT parent_id AS k
    FROM dsl_fk_child
    ORDER BY id
    LIMIT 2) AS l
WHERE EXISTS (
    SELECT 1
    FROM dsl_eq_right AS r
    WHERE l.k > 0 AND dsl_statement_flag(r.k, r.k));
