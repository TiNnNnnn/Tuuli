SELECT l.a, l.b FROM pairs AS l
WHERE EXISTS (SELECT 1 FROM pairs AS r WHERE r.b = l.a AND r.a = l.b)
ORDER BY l.a, l.b;
