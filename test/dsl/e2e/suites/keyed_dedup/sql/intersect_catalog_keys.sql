SELECT k, v FROM dedup_keys_left
INTERSECT
SELECT k, v FROM dedup_keys_right
ORDER BY k NULLS LAST;
