SELECT o.id
FROM keyed_l o
WHERE o.v=(SELECT max(i.v) FROM right_rows i WHERE i.k=o.id HAVING 1/(min(i.v)-9)=1)
ORDER BY o.id;
