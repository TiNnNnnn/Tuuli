SELECT count(*) FROM (
    SELECT v FROM (SELECT v FROM gb_alias UNION ALL SELECT v FROM gb_alias) u GROUP BY v
) g;
