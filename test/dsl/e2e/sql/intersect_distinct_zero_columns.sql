SELECT 'both_empty' AS inputs, count(*) FROM (
    SELECT FROM dsl_bag_pair_left WHERE a > 500
    INTERSECT
    SELECT FROM dsl_bag_pair_right WHERE a > 500
) q
UNION ALL
SELECT 'both_present' AS inputs, count(*) FROM (
    SELECT FROM dsl_bag_pair_left
    INTERSECT
    SELECT FROM dsl_bag_pair_right
) q
UNION ALL
SELECT 'left_empty' AS inputs, count(*) FROM (
    SELECT FROM dsl_bag_pair_left WHERE a > 500
    INTERSECT
    SELECT FROM dsl_bag_pair_right
) q
UNION ALL
SELECT 'right_empty' AS inputs, count(*) FROM (
    SELECT FROM dsl_bag_pair_left
    INTERSECT
    SELECT FROM dsl_bag_pair_right WHERE a > 500
) q
ORDER BY 1;
