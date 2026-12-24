SELECT sum(o.id),
       sum((SELECT max(i.payload)
            FROM dsl_correlated_exists AS i
            HAVING min(i.payload) > 100))
FROM dsl_insub_outer AS o;
