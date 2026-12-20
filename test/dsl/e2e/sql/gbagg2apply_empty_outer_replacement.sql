SELECT sum((SELECT i.payload FROM dsl_correlated_exists AS i)) AS total_payload
FROM dsl_eq_empty_pair_left;
