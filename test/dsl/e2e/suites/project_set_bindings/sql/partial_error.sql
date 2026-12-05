SELECT n IS NULL AS was_null, 1 / (lo - lo) AS quotient
FROM (SELECT lo, lo #~# hi AS n FROM dsl_empty_bounds) src;
