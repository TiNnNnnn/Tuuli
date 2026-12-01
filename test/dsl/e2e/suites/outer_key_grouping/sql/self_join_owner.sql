SELECT o.slot, o.k
FROM pairs_l o
WHERE o.v = (SELECT max(i.v)
             FROM right_rows i JOIN right_rows j
               ON j.k = i.k AND j.k <= o.k)
ORDER BY o.k, o.slot;
