SELECT DISTINCT c.a, c.b
FROM key_pair_parent p JOIN key_pair_child c ON c.b = p.b AND c.a = p.a
ORDER BY c.a, c.b;
