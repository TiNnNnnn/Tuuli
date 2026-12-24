SELECT i FROM quant_outer AS o
WHERE o.v = ALL (SELECT q.v FROM quant_keys AS q WHERE q.k = o.v)
ORDER BY i;
