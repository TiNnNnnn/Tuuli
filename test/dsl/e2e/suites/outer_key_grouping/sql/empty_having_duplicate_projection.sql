SELECT o.v
FROM pairs_l o
WHERE o.v = (SELECT max(i.v) FROM right_rows i
             WHERE i.k=o.k HAVING max(i.v) IS DISTINCT FROM 0)
ORDER BY o.k, o.slot;
