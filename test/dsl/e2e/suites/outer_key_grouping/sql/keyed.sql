SELECT o.id FROM keyed_l AS o WHERE o.v = (SELECT max(i.v) FROM right_rows AS i WHERE i.k = o.id) ORDER BY o.id;
