SELECT l.id, (
    WITH q AS MATERIALIZED (SELECT k FROM dsl_eq_left)
    SELECT count(*) FROM q AS a JOIN q AS b USING (k) WHERE a.k = l.id
) AS matches
FROM dsl_insub_outer AS l ORDER BY l.id;
