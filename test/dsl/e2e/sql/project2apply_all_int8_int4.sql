SELECT o.id,
       o.v > ALL (SELECT i.y FROM dsl_notin_inner AS i WHERE i.set_id = o.id)
FROM dsl_integer_width AS o
ORDER BY o.id;
