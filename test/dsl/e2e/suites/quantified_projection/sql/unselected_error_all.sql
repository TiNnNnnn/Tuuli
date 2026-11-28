SELECT i FROM qp_outer WHERE v = ALL (
  SELECT v FROM (
    SELECT v, 1 / (random() * 0)::int AS unselected FROM qp_inner OFFSET 0
  ) AS s
)
ORDER BY i;
