SELECT count(*),
       count(o.a),
       sum((SELECT max(i.payload) FROM dsl_correlated_exists AS i HAVING min(i.payload) > 100))
FROM dsl_bag_pair_left AS o;
