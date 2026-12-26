SELECT tag, a, b FROM (
    SELECT 'all' AS tag, l.a, l.b FROM dsl_eq_pair_left l
    WHERE l.a < ALL (SELECT l.b FROM dsl_eq_right ORDER BY 1)
    UNION ALL
    SELECT 'any', l.a, l.b FROM dsl_eq_pair_left l
    WHERE l.a < ANY (SELECT l.b FROM dsl_eq_right ORDER BY 1)
    UNION ALL
    SELECT 'empty_all', l.a, l.b FROM dsl_eq_pair_left l
    WHERE l.a < ALL (SELECT l.b FROM dsl_eq_right WHERE k > 100 ORDER BY 1)
    UNION ALL
    SELECT 'empty_any', l.a, l.b FROM dsl_eq_pair_left l
    WHERE l.a < ANY (SELECT l.b FROM dsl_eq_right WHERE k > 100 ORDER BY 1)
) q ORDER BY tag, a NULLS LAST, b NULLS LAST;
