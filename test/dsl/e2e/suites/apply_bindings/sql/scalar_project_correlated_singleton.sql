SELECT o.i, (SELECT v FROM (VALUES (2)) AS rhs(v) WHERE v = o.i) AS observed
FROM binding_left AS o
ORDER BY o.i NULLS FIRST;
