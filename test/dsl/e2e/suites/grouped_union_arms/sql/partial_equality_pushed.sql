SELECT count(*) FROM (
    SELECT v FROM ((SELECT v FROM before_arm GROUP BY v) UNION ALL
                   (SELECT v FROM after_arm GROUP BY v)) u GROUP BY v
) g;
