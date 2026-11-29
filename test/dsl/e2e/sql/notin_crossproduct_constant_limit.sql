SELECT 1 FROM dsl_notin_pairs l WHERE l.a <> ALL (SELECT l.b AS k FROM dsl_eq_right r ORDER BY 1) LIMIT 2 OFFSET 1;
