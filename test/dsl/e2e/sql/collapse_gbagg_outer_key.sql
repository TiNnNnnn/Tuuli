SELECT l.id, (SELECT count(*) FROM (
    SELECT g FROM (
        SELECT g, v FROM dsl_agg_outer GROUP BY g, v, l.id
    ) q GROUP BY g, l.id
) collapsed) FROM dsl_insub_outer l ORDER BY l.id;
