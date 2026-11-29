SELECT o.k, o.slot
FROM pairs_l o
WHERE o.v = (SELECT max(i.v) FROM right_rows i
             WHERE i.k=o.k HAVING min(i.v) IS DISTINCT FROM max(i.v))
ORDER BY o.k, o.slot;
