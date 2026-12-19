SELECT id FROM dsl_numeric_fk_child
EXCEPT
SELECT a FROM dsl_bag_pair_right WHERE 10 / (2 - a) > 0;
