SELECT o.k, NOT EXISTS (SELECT 1 FROM dsl_notin_pairs AS i WHERE i.a = o.k) AS hit
FROM (SELECT k FROM dsl_eq_left ORDER BY k DESC LIMIT 1) AS o;
