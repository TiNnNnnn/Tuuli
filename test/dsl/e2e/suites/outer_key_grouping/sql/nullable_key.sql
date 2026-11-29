SELECT o.id, o.owner_key IS NULL FROM nullable_key_l AS o WHERE o.v = (SELECT max(i.v) FROM right_rows AS i WHERE i.k = o.id) ORDER BY o.id;
