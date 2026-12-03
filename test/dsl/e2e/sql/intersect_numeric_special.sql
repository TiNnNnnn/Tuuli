SELECT trim_scale(v)::text FROM (
    SELECT v FROM (VALUES ('NaN'::numeric), ('NaN'), ('Infinity'), ('-Infinity'),
                          (1.0), (2.50), (NULL)) AS lhs(v)
    INTERSECT
    SELECT v FROM (VALUES ('NaN'::numeric), ('-Infinity'), (1.00), (NULL)) AS rhs(v)
) AS result ORDER BY result.v NULLS LAST;
