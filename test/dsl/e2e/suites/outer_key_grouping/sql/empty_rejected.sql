SELECT o.id
FROM keyed_l o
WHERE o.v=(SELECT max(i.v) FROM right_rows i WHERE i.k=o.id HAVING max(i.v) IS NULL)
ORDER BY o.id;
