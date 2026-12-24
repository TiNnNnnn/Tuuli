SELECT sum(o.id),
       sum((SELECT g.smallest
            FROM (SELECT max(i.payload) AS largest, min(i.payload) AS smallest
                  FROM dsl_correlated_exists AS i) AS g
            WHERE g.largest < 100))
FROM dsl_insub_outer AS o;
