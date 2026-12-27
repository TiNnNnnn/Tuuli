SELECT u.k
FROM (SELECT parent_id AS k FROM dsl_fk_child
      UNION ALL SELECT k FROM dsl_eq_left LIMIT 20) AS u
WHERE u.k IS NOT NULL AND u.k IN (SELECT id FROM dsl_fk_parent)
ORDER BY 1;
