SELECT o.id FROM keyed_l o JOIN LATERAL
  (SELECT count(*) AS n FROM right_rows i WHERE i.k=o.id HAVING count(*) >= 0) x
  ON x.n = o.id - 4
ORDER BY o.id;
