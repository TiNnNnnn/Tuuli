SELECT count(*) FROM (
    SELECT v FROM (SELECT v FROM before_arm UNION ALL SELECT v FROM after_arm) u GROUP BY v
) g;
