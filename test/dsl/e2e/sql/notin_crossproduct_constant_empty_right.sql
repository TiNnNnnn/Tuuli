SELECT -7::int4, NULL::int4, true FROM dsl_eq_pair_left l WHERE l.a <> ALL (SELECT l.b AS k FROM dsl_eq_right r WHERE r.k > 100 ORDER BY 1);
