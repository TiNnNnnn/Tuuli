SELECT n #~# (6 / (2 - n)) AS value
FROM (SELECT lo #~# hi AS n FROM dsl_srf_bounds WHERE lo = 1) expanded
LIMIT 7;
