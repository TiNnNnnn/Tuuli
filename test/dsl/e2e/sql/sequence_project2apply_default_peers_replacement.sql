SELECT o.a, o.b,
       sum((SELECT max(i.payload)
            FROM dsl_correlated_exists AS i
            WHERE i.k = o.a)) OVER (ORDER BY o.b NULLS LAST) AS peer_sum
FROM dsl_bag_pair_left AS o
ORDER BY o.a NULLS LAST, o.b NULLS LAST;
