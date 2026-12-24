SELECT 'equal' AS tag, i FROM quant_outer
WHERE v = ALL (SELECT v FROM quant_inner WHERE v IS NOT NULL)
UNION ALL
SELECT 'nullable', i FROM quant_outer WHERE v = ALL (SELECT v FROM quant_inner)
UNION ALL
SELECT 'empty', i FROM quant_outer WHERE v = ALL (SELECT v FROM quant_empty)
ORDER BY tag, i;
