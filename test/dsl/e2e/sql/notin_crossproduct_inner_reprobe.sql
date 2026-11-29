SELECT l.a,l.b FROM dsl_notin_reprobe l WHERE l.a <> ALL (SELECT l.b AS k FROM dsl_eq_right r ORDER BY 1) ORDER BY l.a NULLS LAST,l.b NULLS LAST;
