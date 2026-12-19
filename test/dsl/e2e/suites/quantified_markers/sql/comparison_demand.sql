SELECT o.g, (o.lhs / (o.g - 1)) = ANY (SELECT i.rhs FROM marker_inner i WHERE i.g = o.g)
FROM marker_outer o WHERE o.g = 1;
