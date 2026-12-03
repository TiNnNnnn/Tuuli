SELECT lo, lo IS NULL FROM dsl_srf_bounds b
WHERE NOT EXISTS (SELECT b.lo #~# b.hi FROM (VALUES (1)) v(k))
ORDER BY lo NULLS LAST;
