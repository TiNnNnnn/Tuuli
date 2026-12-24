SELECT c.id, r.id
FROM dsl_fk_child AS c
LEFT JOIN (
    SELECT id FROM dsl_fk_parent
    EXCEPT ALL
    SELECT l.a FROM dsl_bag_pair_left l CROSS JOIN dsl_bag_pair_right r
    OFFSET 1
) AS r ON FALSE
ORDER BY c.id;
