SELECT max(1 / (a - 1)) AS k FROM dsl_bag_pair_left
EXCEPT ALL
SELECT max(b) FROM dsl_bag_pair_right;
