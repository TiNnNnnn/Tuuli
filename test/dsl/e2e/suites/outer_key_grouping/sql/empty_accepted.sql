SELECT o.id FROM keyed_l o CROSS JOIN LATERAL (SELECT max(i.v) AS m FROM right_rows i WHERE i.k=o.id HAVING max(i.v) IS NULL) x WHERE x.m IS NULL
ORDER BY o.id;
