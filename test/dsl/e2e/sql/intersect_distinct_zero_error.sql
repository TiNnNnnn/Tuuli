SELECT count(*) FROM (
    SELECT FROM dsl_bag_pair_left
    INTERSECT
    SELECT FROM dsl_bag_pair_right WHERE 10 / (2 - a) > 0
) q;
