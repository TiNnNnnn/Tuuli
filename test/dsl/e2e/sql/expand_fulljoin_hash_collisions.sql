SELECT l.k, r.k,
       pg_catalog.hashint8(0::bigint) = pg_catalog.hashint8(4294967297::bigint)
       AND pg_catalog.hashint8(1::bigint) = pg_catalog.hashint8(4294967296::bigint) AS colliding
FROM dsl_hash_collision_left AS l FULL JOIN dsl_hash_collision_right AS r ON l.k = r.k
ORDER BY l.k NULLS LAST, r.k NULLS LAST;
