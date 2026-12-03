SELECT coalesce(k::text, '<null>') FROM (
    SELECT k FROM (VALUES (NULL::int,0,4), (NULL,1,6), (1,1,7), (1,2,8), (1,2,1)) AS input(k,j,v)
    GROUP BY k,j HAVING max(v) <= 7
    EXCEPT ALL VALUES (NULL::int)
) AS result ORDER BY k NULLS LAST;
