SELECT l.id, (SELECT count(*) FROM (
    SELECT DISTINCT q.x FROM (
        SELECT DISTINCT l.id AS x FROM dsl_agg_outer AS i WHERE i.g = l.id
    ) q
) collapsed) FROM (VALUES (1), (2), (99), (NULL::int)) l(id) ORDER BY l.id;
