SELECT o.g, o.lhs = ALL (SELECT i.rhs FROM marker_inner i WHERE i.g = o.g) AS observed
FROM marker_outer o ORDER BY o.g;
